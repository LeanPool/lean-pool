/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.SolomonTopology
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Order.IsLUB

/-!
# Maximal sequence families for Solomon's scattered space

At each level, Zorn's lemma chooses a maximal almost-disjoint family of increasing
sequence ranges. Reflection across the level supplies each middle point's support.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology Filter

namespace TopologyByExample

/-- A prescribed class of infinite subsets admits a maximal almost-disjoint subfamily. -/
theorem exists_restricted_maximal_almostDisjoint {α : Type*} (P : Set α → Prop)
    (hP : ∀ s, P s → s.Infinite) :
    ∃ A : Set (Set α), (∀ s ∈ A, P s) ∧ A.Pairwise (fun s t ↦ (s ∩ t).Finite) ∧
      ∀ t, P t → ∃ s ∈ A, (s ∩ t).Infinite := by
  classical
  let Q : Set (Set α) → Prop := fun A ↦
    (∀ s ∈ A, P s) ∧ A.Pairwise (fun s t ↦ (s ∩ t).Finite)
  have hbound : ∀ c ⊆ {A | Q A}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {A | Q A}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro s ⟨A, hA, hs⟩
      exact (hc hA).1 s hs
    · rintro s ⟨A, hA, hs⟩ t ⟨B, hB, ht⟩ hst
      rcases hchain.total hA hB with hAB | hBA
      · exact (hc hB).2 (hAB hs) ht hst
      · exact (hc hA).2 hs (hBA ht) hst
  obtain ⟨A, _, hmax⟩ := zorn_subset_nonempty {A | Q A} hbound ∅ (by simp [Q])
  refine ⟨A, hmax.1.1, hmax.1.2, ?_⟩
  intro t ht
  by_contra hn
  have hfin : ∀ s ∈ A, (s ∩ t).Finite := by
    intro s hs
    exact not_infinite.mp (fun h ↦ hn ⟨s, hs, h⟩)
  have hins : Q (insert t A) := by
    constructor
    · intro s hs
      rcases hs with rfl | hs
      · exact ht
      · exact hmax.1.1 s hs
    · intro s hs u hu hsu
      rcases hs with rfl | hs <;> rcases hu with rfl | hu
      · exact (hsu rfl).elim
      · simpa only [inter_comm] using hfin u hu
      · exact hfin s hs
      · exact hmax.1.2 hs hu hsu
  have htA := hmax.2 hins (subset_insert t A) (mem_insert t A)
  exact hP t ht (by simpa using hfin t htA)

namespace Solomon

/-- The permitted increasing sequence ranges below a level. -/
def LeftSequence (r : SolomonInterval) (s : Set ℝ) : Prop :=
  ∃ u : ℕ → ℝ, StrictMono u ∧
    (∀ n, u n ∈ Ioo ((r : ℝ) - min (r : ℝ) (1 - r)) r) ∧
    Tendsto u atTop (𝓝 (r : ℝ)) ∧ range u = s

/-- Each permitted range is infinite. -/
theorem LeftSequence.infinite {r : SolomonInterval} {s : Set ℝ} (hs : LeftSequence r s) :
    s.Infinite := by
  obtain ⟨u, hu, _, _, rfl⟩ := hs
  exact infinite_range_of_injective hu.injective

/-- A maximal almost-disjoint permitted family exists at every level. -/
theorem exists_family (r : SolomonInterval) :
    ∃ A : Set (Set ℝ), (∀ s ∈ A, LeftSequence r s) ∧
      A.Pairwise (fun s t ↦ (s ∩ t).Finite) ∧
      ∀ t, LeftSequence r t → ∃ s ∈ A, (s ∩ t).Infinite :=
  exists_restricted_maximal_almostDisjoint (LeftSequence r) fun _ hs ↦ hs.infinite

/-- A fixed maximal family at a level. -/
noncomputable def family (r : SolomonInterval) : Set (Set ℝ) := (exists_family r).choose

/-- Members of the fixed family are permitted sequence ranges. -/
theorem family_leftSequence {r : SolomonInterval} {s : Set ℝ} (hs : s ∈ family r) :
    LeftSequence r s := (exists_family r).choose_spec.1 s hs

/-- Distinct members of the fixed family have finite intersection. -/
theorem family_finite_inter (r : SolomonInterval) :
    (family r).Pairwise (fun s t ↦ (s ∩ t).Finite) := (exists_family r).choose_spec.2.1

/-- Every permitted sequence meets some chosen sequence infinitely often. -/
theorem family_meets {r : SolomonInterval} {t : Set ℝ} (ht : LeftSequence r t) :
    ∃ s ∈ family r, (s ∩ t).Infinite := (exists_family r).choose_spec.2.2 t ht

/-- Reflection about a real level. -/
def reflect (r x : ℝ) : ℝ := 2 * r - x

/-- Reflection is injective. -/
theorem reflect_injective (r : ℝ) : Function.Injective (reflect r) := by
  intro x y hxy
  dsimp [reflect] at hxy
  linarith

/-- A sequence range together with its reflection. -/
def realSupport (r : ℝ) (s : Set ℝ) : Set ℝ := s ∪ reflect r '' s

/-- Outside every neighbourhood of its limit, a convergent sequence has finite range. -/
theorem finite_range_diff_of_tendsto {u : ℕ → ℝ} {r : ℝ}
    (hu : Tendsto u atTop (𝓝 r)) {U : Set ℝ} (hU : U ∈ 𝓝 r) :
    (range u \ U).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu hU)
  apply ((finite_Iio N).image u).subset
  rintro x ⟨⟨n, rfl⟩, hnU⟩
  exact ⟨n, lt_of_not_ge (fun hn ↦ hnU (hN n hn)), rfl⟩

/-- Reflected supports converge cofinitely to the common real level. -/
theorem LeftSequence.support_converges {r : SolomonInterval} {s : Set ℝ}
    (hs : LeftSequence r s) {U : Set ℝ} (hU : IsOpen U) (hrU : (r : ℝ) ∈ U) :
    (realSupport r s \ U).Finite := by
  obtain ⟨u, _, _, hu, rfl⟩ := hs
  have href : Tendsto (fun n ↦ reflect r (u n)) atTop (𝓝 (r : ℝ)) := by
    simpa only [reflect, show 2 * (r : ℝ) - r = r by ring] using (tendsto_const_nhds.sub hu :
      Tendsto (fun n ↦ 2 * (r : ℝ) - u n) atTop (𝓝 (2 * r - r)))
  rw [realSupport, union_sdiff_distrib, ← range_comp]
  exact (finite_range_diff_of_tendsto hu (hU.mem_nhds hrU)).union
    (finite_range_diff_of_tendsto href (hU.mem_nhds hrU))

/-- Every support lies in the isolated interval and is bounded strictly below one. -/
theorem LeftSequence.support_bounds {r : SolomonInterval} {s : Set ℝ}
    (hs : LeftSequence r s) :
    realSupport r s ⊆ Ioo 0 1 ∧ ∃ t : ℝ, t < 1 ∧ ∀ x ∈ realSupport r s, x ≤ t := by
  obtain ⟨u, hu, hmem, _, rfl⟩ := hs
  let t : ℝ := max r (2 * r - u 0)
  have ht : t < 1 := by
    have h0 := (hmem 0).1
    have hmin := min_le_right (r : ℝ) (1 - r)
    exact max_lt r.property.2 (by linarith)
  have hbound : ∀ x ∈ realSupport r (range u), 0 < x ∧ x ≤ t := by
    intro x hx
    rcases hx with ⟨n, rfl⟩ | ⟨_, ⟨n, rfl⟩, rfl⟩
    · have hn := (hmem n).1
      have hmin := min_le_left (r : ℝ) (1 - r)
      exact ⟨by linarith, (hmem n).2.le.trans (le_max_left _ _)⟩
    · have hn := (hmem n).2
      have hmono := hu.monotone (Nat.zero_le n)
      exact ⟨by dsimp [reflect]; linarith [r.property.1],
        (show reflect r (u n) ≤ 2 * r - u 0 by dsimp [reflect]; linarith).trans
          (le_max_right _ _)⟩
  exact ⟨fun x hx ↦ ⟨(hbound x hx).1, (hbound x hx).2.trans_lt ht⟩,
    t, ht, fun x hx ↦ (hbound x hx).2⟩

/-- Supports at distinct real levels have finite intersection. -/
theorem finite_inter_of_ne_level {r q : SolomonInterval} {s t : Set ℝ}
    (hs : LeftSequence r s) (ht : LeftSequence q t) (hrq : r ≠ q) :
    (realSupport r s ∩ realSupport q t).Finite := by
  have hrq' : (r : ℝ) ≠ q := fun h ↦ hrq (Subtype.ext h)
  obtain ⟨U, V, hU, hV, hrU, hqV, hUV⟩ := t2_separation hrq'
  apply ((hs.support_converges hU hrU).union (ht.support_converges hV hqV)).subset
  intro x hx
  by_cases hxU : x ∈ U
  · exact Or.inr ⟨hx.2, fun hxV ↦ hUV.le_bot ⟨hxU, hxV⟩⟩
  · exact Or.inl ⟨hx.1, hxU⟩

/-- At one level, finite intersections remain finite after reflection. -/
theorem finite_inter_same_level {r : SolomonInterval} {s t : Set ℝ}
    (hs : LeftSequence r s) (ht : LeftSequence r t) (hst : (s ∩ t).Finite) :
    (realSupport r s ∩ realSupport r t).Finite := by
  have hleft : ∀ a ∈ s, a < (r : ℝ) := by
    obtain ⟨u, _, hu, _, rfl⟩ := hs
    rintro a ⟨n, rfl⟩
    exact (hu n).2
  have hleft' : ∀ a ∈ t, a < (r : ℝ) := by
    obtain ⟨u, _, hu, _, rfl⟩ := ht
    rintro a ⟨n, rfl⟩
    exact (hu n).2
  apply (hst.union (hst.image (reflect r))).subset
  rintro x ⟨hx, hy⟩
  rcases hx with hx | ⟨a, ha, rfl⟩ <;> rcases hy with hy | ⟨b, hb, hab⟩
  · exact Or.inl ⟨hx, hy⟩
  · have h1 := hleft x hx
    have h2 := hleft' b hb
    dsimp [reflect] at hab
    linarith
  · have h1 := hleft a ha
    have h2 := hleft' _ hy
    dsimp [reflect] at h2
    linarith
  · have hba := reflect_injective r hab
    subst b
    exact Or.inr ⟨a, ⟨ha, hb⟩, rfl⟩

/-- Labels of Solomon's middle layer. -/
def Middle := Σ r : SolomonInterval, family r

/-- The concrete support system selected by the maximal families. -/
noncomputable def system : SolomonSystem where
  Middle := Middle
  level a := a.1
  support a := (fun x : SolomonInterval ↦ (x : ℝ)) ⁻¹' realSupport a.1 a.2
  finite_inter := by
    intro a b hab
    have hfin : (realSupport a.1 a.2 ∩ realSupport b.1 b.2).Finite := by
      by_cases hr : a.1 = b.1
      · obtain ⟨r, s⟩ := a
        obtain ⟨q, t⟩ := b
        dsimp at hr
        subst q
        have hst : s.val ≠ t.val := by
          intro h
          exact hab (by congr 1; exact Subtype.ext h)
        exact finite_inter_same_level (family_leftSequence s.property)
          (family_leftSequence t.property) (family_finite_inter r s.property t.property hst)
      · exact finite_inter_of_ne_level (family_leftSequence a.2.property)
          (family_leftSequence b.2.property) hr
    exact hfin.preimage Subtype.val_injective.injOn
  converges := by
    intro a U hU haU
    exact ((family_leftSequence a.2.property).support_converges hU haU).preimage
      Subtype.val_injective.injOn
  bounded := by
    intro a
    obtain ⟨t, ht, hbound⟩ := (family_leftSequence a.2.property).support_bounds.2
    exact ⟨t, ht, fun x hx ↦ hbound x hx⟩

end Solomon

/-- Solomon's scattered space from maximal reflected sequence families. -/
abbrev SolomonScattered := SolomonSystem.Space Solomon.system

end TopologyByExample
