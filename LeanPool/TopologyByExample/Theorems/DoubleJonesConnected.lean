/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DoubleJonesProperties
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover
public import LeanPool.TopologyByExample.Theorems.PathToArc
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Order.SuccPred.Int

/-!
# Connectedness, countable metacompactness, and deletion in the double Jones construction

Nonempty alternating gluing loci join connected (or path-connected) levels into a connected
(or path-connected) chain, with the same argument applying to either tail including its ideal end.
When the levels are locally connected (or locally path connected), so are both the double Jones
space and its deleted variant obtained by removing the lower ideal end.

Countable metacompactness passes from the level space to both the full and deleted double Jones
spaces via a countable closed cover by the levels and ideal singletons. When the level space is
completely regular and Hausdorff, the deleted double Jones space is functionally Hausdorff, while
any coincidence of continuous `[0, 1]`-valued functions at the two ends of the full space prevents
the deleted space from being completely regular.

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace TopologyByExample.DoubleJones.Data

variable {Y : Type*} [TopologicalSpace Y] (d : Data Y)

/-! ### Alternating gluing identities and tails -/

/-- An even pair of levels has identical representatives on the first gluing locus. -/
theorem chart_add_one_of_even {n : ℤ} (hn : n % 2 = 0) {y : Y} (hy : y ∈ d.H) :
    d.chart n y = d.chart (n + 1) y := by
  simp only [chart, slot, hy, ↓reduceIte]
  congr 1
  omega

/-- An odd pair of levels has identical representatives on the second gluing locus. -/
theorem chart_add_one_of_odd {n : ℤ} (hn : n % 2 ≠ 0) {y : Y} (hy : y ∈ d.K) :
    d.chart n y = d.chart (n + 1) y := by
  have hH : y ∉ d.H := fun h ↦ disjoint_left.mp d.disjoint h hy
  simp only [chart, slot, hH, hy, ↓reduceIte]
  congr 1
  omega

/-- Adjacent levels meet when both alternating gluing loci are nonempty. -/
theorem adjacent_ranges_inter (hH : d.H.Nonempty) (hK : d.K.Nonempty) (n : ℤ) :
    (range (d.chart n) ∩ range (d.chart (Order.succ n))).Nonempty := by
  by_cases hn : n % 2 = 0
  · obtain ⟨y, hy⟩ := hH
    exact ⟨d.chart n y, mem_range_self y, y, by
      simpa using (d.chart_add_one_of_even hn hy).symm⟩
  · obtain ⟨y, hy⟩ := hK
    exact ⟨d.chart n y, mem_range_self y, y, by
      simpa using (d.chart_add_one_of_odd hn hy).symm⟩

/-- The lower ideal singleton is always closed in the double Jones space. -/
theorem isClosed_singleton_neg : IsClosed ({Space.neg} : Set (Space d)) := by
  rw [← isOpen_compl_iff, d.isOpen_iff]
  refine ⟨fun n ↦ ?_, by simp, fun _ ↦ ⟨0, fun _ _ _ ↦ by simp [chart]⟩⟩
  have h : d.chart n ⁻¹' ({Space.neg}ᶜ : Set (Space d)) = univ := by
    ext y; simp [chart]
  rw [h]; exact isOpen_univ

/-- The upper ideal singleton is always closed in the double Jones space. -/
theorem isClosed_singleton_pos : IsClosed ({Space.pos} : Set (Space d)) := by
  rw [← isOpen_compl_iff, d.isOpen_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ ⟨0, fun _ _ _ ↦ by simp [chart]⟩, by simp⟩
  have h : d.chart n ⁻¹' ({Space.pos}ᶜ : Set (Space d)) = univ := by
    ext y; simp [chart]
  rw [h]; exact isOpen_univ

/-- The upper tail of the glued chain, together with its ideal end. -/
def upperTail (N : ℤ) : Set (Space d) :=
  insert .pos (⋃ n ∈ Ici N, range (d.chart n))

/-- The lower tail of the glued chain, together with its ideal end. -/
def lowerTail (N : ℤ) : Set (Space d) :=
  insert .neg (⋃ n ∈ Iic N, range (d.chart n))

/-- Every upper tail is a neighbourhood of the upper ideal end. -/
theorem upperTail_mem_nhds (N : ℤ) : d.upperTail N ∈ 𝓝 (Space.pos : Space d) := by
  let V : Set (Space d) :=
    insert .pos ((⋃ n ∈ Ioi (N + 1), range (d.chart n)) ∪
      d.chart (N + 1) '' (if (N + 1) % 2 = 0 then d.Kᶜ else d.Hᶜ))
  have hVo : IsOpen V := by
    apply d.isOpen_iff.mpr
    refine ⟨fun k ↦ ?_, ?_, fun _ ↦ ⟨N + 2, fun n hn y ↦
      Or.inr (Or.inl (mem_iUnion₂.mpr ⟨n, mem_Ioi.mpr (by omega), mem_range_self y⟩))⟩⟩
    · by_cases hk : N + 1 < k
      · have he : d.chart k ⁻¹' V = univ := eq_univ_of_forall fun y ↦
          Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k, hk, mem_range_self y⟩))
        rw [he]; exact isOpen_univ
      · by_cases hkeq : k = N + 1
        · subst k
          have he : d.chart (N + 1) ⁻¹' V = if (N + 1) % 2 = 0 then d.Kᶜ else d.Hᶜ := by
            ext y
            constructor
            · rintro (h | h | ⟨z, hz, heq⟩)
              · simp [chart] at h
              · obtain ⟨n, hn, z, hzeq⟩ := mem_iUnion₂.mp h
                have hn' : N + 1 < n := mem_Ioi.mp hn
                obtain ⟨hs, hzy⟩ := Space.point.inj hzeq
                subst hzy
                have hnb := d.nearby hs
                have hne : n = N + 2 := by omega
                subst n
                split_ifs with hp
                · intro hyK
                  have hyH : z ∉ d.H := disjoint_right.mp d.disjoint hyK
                  simp [slot, hyH, hyK] at hs
                  omega
                · intro hyH
                  simp [slot, hyH] at hs
                  omega
              · exact (Space.point.inj heq).2 ▸ hz
            · intro hy
              exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
          rw [he]
          split_ifs
          · exact d.closedK.isOpen_compl
          · exact d.closedH.isOpen_compl
        · have he : d.chart k ⁻¹' V = ∅ := by
            apply eq_empty_of_forall_notMem
            rintro y (h | h | ⟨z, hz, heq⟩)
            · simp [chart] at h
            · obtain ⟨n, hn, z, hzeq⟩ := mem_iUnion₂.mp h
              have hn' : N + 1 < n := mem_Ioi.mp hn
              obtain ⟨hs, hzy⟩ := Space.point.inj hzeq
              subst hzy
              have := d.nearby hs
              omega
            · obtain ⟨hs, hzy⟩ := Space.point.inj heq
              subst hzy
              have := d.nearby hs
              have hke : k = N := by omega
              subst k
              split_ifs at hz with hp
              · by_cases hzH : z ∈ d.H
                · simp [slot, hzH] at hs; omega
                · by_cases hzK : z ∈ d.K
                  · exact hz hzK
                  · simp [slot, hzH, hzK] at hs
              · by_cases hzH : z ∈ d.H
                · exact hz hzH
                · by_cases hzK : z ∈ d.K
                  · simp [slot, hzH, hzK] at hs; omega
                  · simp [slot, hzH, hzK] at hs
          rw [he]; exact isOpen_empty
    · rintro (h | h | ⟨z, _, h⟩)
      · cases h
      · obtain ⟨n, _, y, hy⟩ := mem_iUnion₂.mp h; cases hy
      · cases h
  refine mem_of_superset (hVo.mem_nhds (mem_insert _ _)) ?_
  rintro x (rfl | h | ⟨y, _, rfl⟩)
  · exact mem_insert _ _
  · obtain ⟨n, hn, y, rfl⟩ := mem_iUnion₂.mp h
    have hn' : N + 1 < n := mem_Ioi.mp hn
    exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨n, mem_Ici.mpr (by omega), mem_range_self y⟩)
  · exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨N + 1, mem_Ici.mpr (by omega), mem_range_self y⟩)

/-- Every lower tail is a neighbourhood of the lower ideal end. -/
theorem lowerTail_mem_nhds (N : ℤ) : d.lowerTail N ∈ 𝓝 (Space.neg : Space d) := by
  let V : Set (Space d) :=
    insert .neg ((⋃ n ∈ Iio (N - 1), range (d.chart n)) ∪
      d.chart (N - 1) '' (if (N - 1) % 2 = 0 then d.Hᶜ else d.Kᶜ))
  have hVo : IsOpen V := by
    apply d.isOpen_iff.mpr
    refine ⟨fun k ↦ ?_, fun _ ↦ ⟨N - 2, fun n hn y ↦
      Or.inr (Or.inl (mem_iUnion₂.mpr ⟨n, mem_Iio.mpr (by omega), mem_range_self y⟩))⟩, ?_⟩
    · by_cases hk : k < N - 1
      · have he : d.chart k ⁻¹' V = univ := eq_univ_of_forall fun y ↦
          Or.inr (Or.inl (mem_iUnion₂.mpr ⟨k, hk, mem_range_self y⟩))
        rw [he]; exact isOpen_univ
      · by_cases hkeq : k = N - 1
        · subst k
          have he : d.chart (N - 1) ⁻¹' V = if (N - 1) % 2 = 0 then d.Hᶜ else d.Kᶜ := by
            ext y
            constructor
            · rintro (h | h | ⟨z, hz, heq⟩)
              · simp [chart] at h
              · obtain ⟨n, hn, z, hzeq⟩ := mem_iUnion₂.mp h
                have hn' : n < N - 1 := mem_Iio.mp hn
                obtain ⟨hs, hzy⟩ := Space.point.inj hzeq
                subst hzy
                have hnb := d.nearby hs
                have hne : n = N - 2 := by omega
                subst n
                split_ifs with hp
                · intro hzH
                  simp [slot, hzH] at hs
                  omega
                · intro hzK
                  have hzH : z ∉ d.H := disjoint_right.mp d.disjoint hzK
                  simp [slot, hzH, hzK] at hs
                  omega
              · exact (Space.point.inj heq).2 ▸ hz
            · intro hy
              exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
          rw [he]
          split_ifs
          · exact d.closedH.isOpen_compl
          · exact d.closedK.isOpen_compl
        · have he : d.chart k ⁻¹' V = ∅ := by
            apply eq_empty_of_forall_notMem
            rintro y (h | h | ⟨z, hz, heq⟩)
            · simp [chart] at h
            · obtain ⟨n, hn, z, hzeq⟩ := mem_iUnion₂.mp h
              have hn' : n < N - 1 := mem_Iio.mp hn
              obtain ⟨hs, hzy⟩ := Space.point.inj hzeq
              subst hzy
              have := d.nearby hs
              omega
            · obtain ⟨hs, hzy⟩ := Space.point.inj heq
              subst hzy
              have := d.nearby hs
              have hke : k = N := by omega
              subst k
              split_ifs at hz with hp
              · by_cases hzH : z ∈ d.H
                · exact hz hzH
                · by_cases hzK : z ∈ d.K
                  · simp [slot, hzH, hzK] at hs; omega
                  · simp [slot, hzH, hzK] at hs
              · by_cases hzH : z ∈ d.H
                · simp [slot, hzH] at hs; omega
                · by_cases hzK : z ∈ d.K
                  · exact hz hzK
                  · simp [slot, hzH, hzK] at hs
          rw [he]; exact isOpen_empty
    · rintro (h | h | ⟨z, _, h⟩)
      · cases h
      · obtain ⟨n, _, y, hy⟩ := mem_iUnion₂.mp h; cases hy
      · cases h
  refine mem_of_superset (hVo.mem_nhds (mem_insert _ _)) ?_
  rintro x (rfl | h | ⟨y, _, rfl⟩)
  · exact mem_insert _ _
  · obtain ⟨n, hn, y, rfl⟩ := mem_iUnion₂.mp h
    have hn' : n < N - 1 := mem_Iio.mp hn
    exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨n, mem_Iic.mpr (by omega), mem_range_self y⟩)
  · exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨N - 1, mem_Iic.mpr (by omega), mem_range_self y⟩)

/-- The upper ideal end belongs to the closure of every full upper chain. -/
theorem pos_mem_closure_upper [Nonempty Y] (N : ℤ) :
    Space.pos ∈ closure (⋃ n ∈ Ici N, range (d.chart n)) := by
  classical
  apply mem_closure_of_tendsto (d.tendsto_pos (fun _ ↦ Classical.arbitrary Y))
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ mem_iUnion₂.mpr
    ⟨n, hn, mem_range_self _⟩⟩

/-- The lower ideal end belongs to the closure of every full lower chain. -/
theorem neg_mem_closure_lower [Nonempty Y] (N : ℤ) :
    Space.neg ∈ closure (⋃ n ∈ Iic N, range (d.chart n)) := by
  classical
  apply mem_closure_of_tendsto (d.tendsto_neg (fun _ ↦ Classical.arbitrary Y))
  exact eventually_atBot.mpr ⟨N, fun n hn ↦ mem_iUnion₂.mpr
    ⟨n, hn, mem_range_self _⟩⟩

/-! ### Connectedness and local connectedness -/

/-- Each upper tail is preconnected, including its ideal endpoint. -/
theorem isPreconnected_upperTail [ConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) (N : ℤ) :
    IsPreconnected (d.upperTail N) := by
  have h := IsPreconnected.biUnion_of_chain (s := fun n ↦ range (d.chart n))
    (t := Ici N) ordConnected_Ici (fun n _ ↦ isPreconnected_range (d.continuous_chart n))
    (fun n _ _ ↦ d.adjacent_ranges_inter hH hK n)
  exact h.subset_closure (subset_insert ..)
    (insert_subset (d.pos_mem_closure_upper N) subset_closure)

/-- Each lower tail is preconnected, including its ideal endpoint. -/
theorem isPreconnected_lowerTail [ConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) (N : ℤ) :
    IsPreconnected (d.lowerTail N) := by
  have h := IsPreconnected.biUnion_of_chain (s := fun n ↦ range (d.chart n))
    (t := Iic N) ordConnected_Iic (fun n _ ↦ isPreconnected_range (d.continuous_chart n))
    (fun n _ _ ↦ d.adjacent_ranges_inter hH hK n)
  exact h.subset_closure (subset_insert ..)
    (insert_subset (d.neg_mem_closure_lower N) subset_closure)

/-- Connected levels joined along nonempty loci give a connected double Jones space. -/
theorem connectedSpace [ConnectedSpace Y] (hH : d.H.Nonempty) (hK : d.K.Nonempty) :
    ConnectedSpace (Space d) := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨.neg, mem_univ _⟩, ?_⟩
  have hchain := IsPreconnected.iUnion_of_chain
    (fun n ↦ isPreconnected_range (d.continuous_chart n))
    (d.adjacent_ranges_inter hH hK)
  apply hchain.subset_closure (subset_univ _)
  rintro (_ | _ | ⟨n, y⟩) _
  · exact closure_mono (iUnion₂_subset fun n _ ↦ subset_iUnion (fun n ↦ range (d.chart n)) n)
      (d.neg_mem_closure_lower 0)
  · exact closure_mono (iUnion₂_subset fun n _ ↦ subset_iUnion (fun n ↦ range (d.chart n)) n)
      (d.pos_mem_closure_upper 0)
  · obtain ⟨z, hz⟩ := d.surjective_quotient (.point n y)
    cases z with
    | neg => contradiction
    | pos => contradiction
    | layer m w => exact subset_closure (mem_iUnion.mpr ⟨m, w, hz⟩)

/-- Connected locally connected levels give a locally connected double Jones space. -/
theorem locallyConnectedSpace [ConnectedSpace Y] [LocallyConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) : LocallyConnectedSpace (Space d) := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U hU x hx
  apply d.isOpen_iff.mpr
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · rw [(d.continuous_chart n).continuousOn.preimage_connectedComponentIn x]
    exact isOpen_biUnion fun y _ ↦
      (hU.preimage (d.continuous_chart n)).connectedComponentIn
  · intro hn
    obtain ⟨N, hN⟩ := (d.isOpen_iff.mp hU).2.1 (connectedComponentIn_subset U x hn)
    have ht : d.lowerTail N ⊆ U := insert_subset
      (connectedComponentIn_subset U x hn) (iUnion₂_subset fun n hn ↦ by
        rintro _ ⟨y, rfl⟩; exact hN n hn y)
    have hc := (d.isPreconnected_lowerTail hH hK N).subset_connectedComponentIn
      (mem_insert _ _) ht
    rw [← connectedComponentIn_eq hn] at hc
    exact ⟨N, fun n hn y ↦ hc (mem_insert_of_mem _ (mem_iUnion₂.mpr
      ⟨n, hn, mem_range_self y⟩))⟩
  · intro hp
    obtain ⟨N, hN⟩ := (d.isOpen_iff.mp hU).2.2 (connectedComponentIn_subset U x hp)
    have ht : d.upperTail N ⊆ U := insert_subset
      (connectedComponentIn_subset U x hp) (iUnion₂_subset fun n hn ↦ by
        rintro _ ⟨y, rfl⟩; exact hN n hn y)
    have hc := (d.isPreconnected_upperTail hH hK N).subset_connectedComponentIn
      (mem_insert _ _) ht
    rw [← connectedComponentIn_eq hp] at hc
    exact ⟨N, fun n hn y ↦ hc (mem_insert_of_mem _ (mem_iUnion₂.mpr
      ⟨n, hn, mem_range_self y⟩))⟩

/-! ### Path connectedness and local path connectedness -/

private theorem continuousOn_zig {seg : ℕ → unitInterval → Space d}
    (hcont : ∀ j, Continuous (seg j)) (hglue : ∀ j, seg j 1 = seg (j + 1) 0) :
    ContinuousOn (fun s : ℝ ↦ seg ⌊s⌋₊ (projIcc 0 1 zero_le_one (s - ⌊s⌋₊))) (Ici 0) := by
  let zig (s : ℝ) : Space d := seg ⌊s⌋₊ (projIcc 0 1 zero_le_one (s - ⌊s⌋₊))
  have hseg (j : ℕ) :
      EqOn zig (fun s ↦ seg j (projIcc 0 1 zero_le_one (s - j))) (Icc (j : ℝ) (j + 1)) := by
    intro s ⟨hs0, hs1⟩
    rcases hs1.eq_or_lt with rfl | hslt
    · have hf : ⌊(j : ℝ) + 1⌋₊ = j + 1 := by
        rw [← Nat.cast_succ, Nat.floor_natCast]
      have h0 : projIcc (0 : ℝ) 1 zero_le_one (((j : ℝ) + 1) - ((j + 1 : ℕ) : ℝ)) = 0 := by
        ext; simp
      have h1 : projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) + 1 - j) = 1 := by
        ext; simp
      simp only [zig, hf, h0, h1, hglue j]
    · have hs_nonneg : 0 ≤ s := (Nat.cast_nonneg j).trans hs0
      have hf : ⌊s⌋₊ = j := (Nat.floor_eq_iff hs_nonneg).mpr ⟨hs0, hslt⟩
      simp [zig, hf]
  intro s hs
  set j := ⌊s⌋₊
  have hjle : (j : ℝ) ≤ s := Nat.floor_le hs
  have hslt : s < (j : ℝ) + 1 := Nat.lt_floor_add_one s
  rcases hjle.eq_or_lt with hjeq | hjlt
  · rcases j with _ | k
    · have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] s := by
        rw [← hjeq, Nat.cast_zero]
        exact mem_of_superset (Ico_mem_nhdsGE zero_lt_one) Ico_subset_Icc_self
      have hc : ContinuousAt (fun x : ℝ ↦ seg 0 (projIcc 0 1 zero_le_one (x - (0 : ℕ)))) s :=
        ((hcont 0).comp (continuous_projIcc.comp (continuous_id.sub continuous_const))).continuousAt
      refine hc.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds fun x hx ↦ hseg 0 (by simpa using hx))
        (hseg 0 (by rw [← hjeq]; simp))
    · have hs' : s = (k : ℝ) + 1 := by rw [← hjeq]; push_cast; ring
      have hleft : ContinuousWithinAt zig (Iic s) s := by
        have hnhds : Icc (k : ℝ) (k + 1) ∈ 𝓝[Iic s] s := by
          rw [hs']
          exact mem_of_superset (Ioc_mem_nhdsLE (by linarith)) Ioc_subset_Icc_self
        have hc : ContinuousWithinAt
            (fun x : ℝ ↦ seg k (projIcc 0 1 zero_le_one (x - (k : ℝ)))) (Iic s) s :=
          ((hcont k).comp
            (continuous_projIcc.comp
              (continuous_id.sub continuous_const))).continuousAt.continuousWithinAt
        exact hc.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun x hx ↦ hseg k hx)
          (hseg k (by rw [hs']; exact ⟨by linarith, le_rfl⟩))
      have hright : ContinuousWithinAt zig (Ici s) s := by
        have hnhds : Icc ((k + 1 : ℕ) : ℝ) ((k + 1 : ℕ) + 1) ∈ 𝓝[Ici s] s := by
          rw [hs']
          refine mem_of_superset
            (Ico_mem_nhdsGE (show (k : ℝ) + 1 < (k : ℝ) + 2 by linarith)) ?_
          intro x ⟨h1, h2⟩
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hc : ContinuousWithinAt
            (fun x : ℝ ↦ seg (k + 1) (projIcc 0 1 zero_le_one (x - ((k + 1 : ℕ) : ℝ))))
            (Ici s) s :=
          ((hcont (k + 1)).comp
            (continuous_projIcc.comp
              (continuous_id.sub continuous_const))).continuousAt.continuousWithinAt
        exact hc.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun x hx ↦ hseg (k + 1) hx)
          (hseg (k + 1) (by rw [hs']; exact ⟨by push_cast; linarith, by push_cast; linarith⟩))
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
  · have hnhds : Icc (j : ℝ) (j + 1) ∈ 𝓝 s := Icc_mem_nhds hjlt hslt
    have hc : ContinuousAt (fun x : ℝ ↦ seg j (projIcc 0 1 zero_le_one (x - (j : ℝ)))) s :=
      ((hcont j).comp (continuous_projIcc.comp (continuous_id.sub continuous_const))).continuousAt
    exact (hc.congr
      (Filter.eventuallyEq_of_mem hnhds fun x hx ↦ (hseg j hx).symm)).continuousWithinAt

/-- Every upper tail is path connected when the level space is path connected and both
gluing loci are nonempty. -/
theorem isPathConnected_upperTail [PathConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) (M : ℤ) :
    IsPathConnected (d.upperTail M) := by
  obtain ⟨h₀, hh₀⟩ := hH
  obtain ⟨k₀, hk₀⟩ := hK
  obtain ⟨α⟩ := PathConnectedSpace.joined h₀ k₀
  let seg (j : ℕ) (r : unitInterval) : Space d :=
    if (M + j) % 2 = 0 then d.chart (M + j) (α.symm r) else d.chart (M + j) (α r)
  have hseg_cont (j : ℕ) : Continuous (seg j) := by
    dsimp only [seg]
    split_ifs
    · exact (d.continuous_chart _).comp α.symm.continuous
    · exact (d.continuous_chart _).comp α.continuous
  have hseg_glue (j : ℕ) : seg j 1 = seg (j + 1) 0 := by
    dsimp only [seg]
    by_cases hp : (M + (j : ℤ)) % 2 = 0
    · have hp' : (M + ((j + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
      simp only [hp, hp', ↓reduceIte, α.symm.target, α.source]
      have h1 : M + ((j + 1 : ℕ) : ℤ) = (M + j) + 1 := by omega
      rw [h1]
      exact d.chart_add_one_of_even hp hh₀
    · have hp' : (M + ((j + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
      simp only [hp, hp', ↓reduceIte, α.target, α.symm.source]
      have h1 : M + ((j + 1 : ℕ) : ℤ) = (M + j) + 1 := by omega
      rw [h1]
      exact d.chart_add_one_of_odd hp hk₀
  let zig (s : ℝ) : Space d := seg ⌊s⌋₊ (projIcc 0 1 zero_le_one (s - ⌊s⌋₊))
  have hzig_cont : ContinuousOn zig (Ici 0) := d.continuousOn_zig hseg_cont hseg_glue
  let ray (t : unitInterval) : Space d :=
    if t = 1 then .pos else zig ((t : ℝ) / (1 - (t : ℝ)))
  have hray_cont : Continuous ray := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    rcases (unitInterval.le_one t).eq_or_lt with ht1 | ht1
    · have ht_eq : t = 1 := Subtype.ext ht1
      rw [ContinuousAt, show ray t = .pos by simp [ray, ht_eq]]
      refine tendsto_nhds.mpr fun U hU hpos ↦ ?_
      obtain ⟨L, hL⟩ := (d.isOpen_iff.mp hU).2.2 hpos
      let K : ℕ := Int.toNat (L - M)
      have hopen : IsOpen {u : unitInterval | 1 - 1 / ((K : ℝ) + 2) < (u : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have htmem : t ∈ {u : unitInterval | 1 - 1 / ((K : ℝ) + 2) < (u : ℝ)} := by
        change 1 - 1 / ((K : ℝ) + 2) < (t : ℝ)
        rw [ht1]
        have : (0 : ℝ) < 1 / ((K : ℝ) + 2) := by positivity
        linarith
      filter_upwards [hopen.mem_nhds htmem] with u hu
      change ray u ∈ U
      dsimp only [ray]
      split_ifs with hu1
      · exact hpos
      · have hu1' : (u : ℝ) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
        have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr ((unitInterval.le_one u).lt_of_ne hu1')
        have hlt : 1 - (u : ℝ) < 1 / ((K : ℝ) + 2) := by
          change 1 - 1 / ((K : ℝ) + 2) < (u : ℝ) at hu; linarith
        have hK1 : (K : ℝ) ≤ (u : ℝ) / (1 - (u : ℝ)) := by
          rw [le_div_iff₀ h1u]
          have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
          have hmul : (1 - (u : ℝ)) * ((K : ℝ) + 2) < 1 := by
            rwa [lt_div_iff₀ hpos2] at hlt
          nlinarith [unitInterval.nonneg u]
        have hfl : K ≤ ⌊(u : ℝ) / (1 - (u : ℝ))⌋₊ := Nat.le_floor hK1
        have hge : L ≤ M + (⌊(u : ℝ) / (1 - (u : ℝ))⌋₊ : ℤ) := by omega
        dsimp only [zig, seg]
        split_ifs <;> exact hL _ hge _
    · have hopen : IsOpen {u : unitInterval | (u : ℝ) < 1} :=
        isOpen_lt continuous_subtype_val continuous_const
      let f (u : unitInterval) : ℝ := (u : ℝ) / (1 - (u : ℝ))
      have hf : ContinuousAt f t :=
        continuous_subtype_val.continuousAt.div
          (continuous_const.sub continuous_subtype_val).continuousAt (sub_ne_zero.mpr ht1.ne')
      have hf0 : ∀ u : unitInterval, (u : ℝ) < 1 → f u ∈ Ici (0 : ℝ) := fun u hu ↦
        div_nonneg (unitInterval.nonneg u) (sub_pos.mpr hu).le
      have hcomp : ContinuousAt (zig ∘ f) t :=
        (hzig_cont (f t) (hf0 t ht1)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf.tendsto
            (Filter.eventually_of_mem (hopen.mem_nhds ht1) hf0))
      refine hcomp.congr ?_
      filter_upwards [hopen.mem_nhds ht1] with u hu
      have hu1 : u ≠ 1 := fun h ↦ hu.ne (congrArg Subtype.val h)
      simp [ray, f, hu1]
  let startPt : Space d := seg 0 0
  let rayPath : Path startPt .pos :=
    { toFun := ray
      continuous_toFun := hray_cont
      source' := by simp [ray, zig, startPt]
      target' := by simp [ray] }
  have hray_mem (t : unitInterval) : rayPath t ∈ d.upperTail M := by
    change ray t ∈ d.upperTail M
    dsimp only [ray]
    split_ifs
    · exact mem_insert _ _
    · dsimp only [zig, seg]
      split_ifs <;>
        exact mem_insert_of_mem _ (mem_iUnion₂.mpr
          ⟨M + ⌊_⌋₊, mem_Ici.mpr (by omega), mem_range_self _⟩)
  have hjoin_start : JoinedIn (d.upperTail M) startPt .pos := ⟨rayPath, hray_mem⟩
  have hlevel (n : ℤ) (hn : M ≤ n) (y : Y) :
      JoinedIn (d.upperTail M) (d.chart n y) (d.chart n (if n % 2 = 0 then k₀ else h₀)) := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined y (if n % 2 = 0 then k₀ else h₀)
    exact ⟨γ.map (d.continuous_chart n), fun t ↦
      mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨n, hn, mem_range_self _⟩)⟩
  have hchain (j : ℕ) : JoinedIn (d.upperTail M) (seg j 0) startPt := by
    induction j with
    | zero => exact JoinedIn.refl (by simpa only [rayPath.source] using hray_mem 0)
    | succ j ih =>
      have hstep : JoinedIn (d.upperTail M) (seg j 0) (seg j 1) :=
        ⟨⟨⟨seg j, hseg_cont j⟩, rfl, rfl⟩, fun t ↦ by
          dsimp only [seg]
          split_ifs <;>
            exact mem_insert_of_mem _ (mem_iUnion₂.mpr
              ⟨M + j, mem_Ici.mpr (by omega), mem_range_self _⟩)⟩
      rw [hseg_glue j] at hstep
      exact hstep.symm.trans ih
  refine ⟨.pos, mem_insert _ _, fun {x} hx ↦ ?_⟩
  rcases hx with rfl | hx
  · exact JoinedIn.refl (mem_insert _ _)
  · obtain ⟨n, hn, y, rfl⟩ := mem_iUnion₂.mp hx
    have hn' : M ≤ n := mem_Ici.mp hn
    let j : ℕ := Int.toNat (n - M)
    have hnj : M + (j : ℤ) = n := by omega
    have hseg0 : seg j 0 = d.chart n (if n % 2 = 0 then k₀ else h₀) := by
      dsimp only [seg]
      rw [hnj]
      split_ifs <;> simp
    exact ((hlevel n hn' y).trans (hseg0 ▸ hchain j) |>.trans hjoin_start).symm

/-- Every lower tail is path connected when the level space is path connected and both
gluing loci are nonempty. -/
theorem isPathConnected_lowerTail [PathConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) (M : ℤ) :
    IsPathConnected (d.lowerTail M) := by
  obtain ⟨h₀, hh₀⟩ := hH
  obtain ⟨k₀, hk₀⟩ := hK
  obtain ⟨α⟩ := PathConnectedSpace.joined h₀ k₀
  let seg (j : ℕ) (r : unitInterval) : Space d :=
    if (M - j) % 2 = 0 then d.chart (M - j) (α r) else d.chart (M - j) (α.symm r)
  have hseg_cont (j : ℕ) : Continuous (seg j) := by
    dsimp only [seg]
    split_ifs
    · exact (d.continuous_chart _).comp α.continuous
    · exact (d.continuous_chart _).comp α.symm.continuous
  have hseg_glue (j : ℕ) : seg j 1 = seg (j + 1) 0 := by
    dsimp only [seg]
    by_cases hp : (M - (j : ℤ)) % 2 = 0
    · have hp' : (M - ((j + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
      simp only [hp, hp', ↓reduceIte, α.target, α.symm.source]
      have h1 : M - (j : ℤ) = (M - ((j + 1 : ℕ) : ℤ)) + 1 := by omega
      rw [h1]
      exact (d.chart_add_one_of_odd hp' hk₀).symm
    · have hp' : (M - ((j + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
      simp only [hp, hp', ↓reduceIte, α.symm.target, α.source]
      have h1 : M - (j : ℤ) = (M - ((j + 1 : ℕ) : ℤ)) + 1 := by omega
      rw [h1]
      exact (d.chart_add_one_of_even hp' hh₀).symm
  let zig (s : ℝ) : Space d := seg ⌊s⌋₊ (projIcc 0 1 zero_le_one (s - ⌊s⌋₊))
  have hzig_cont : ContinuousOn zig (Ici 0) := d.continuousOn_zig hseg_cont hseg_glue
  let ray (t : unitInterval) : Space d :=
    if t = 1 then .neg else zig ((t : ℝ) / (1 - (t : ℝ)))
  have hray_cont : Continuous ray := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    rcases (unitInterval.le_one t).eq_or_lt with ht1 | ht1
    · have ht_eq : t = 1 := Subtype.ext ht1
      rw [ContinuousAt, show ray t = .neg by simp [ray, ht_eq]]
      refine tendsto_nhds.mpr fun U hU hneg ↦ ?_
      obtain ⟨L, hL⟩ := (d.isOpen_iff.mp hU).2.1 hneg
      let K : ℕ := Int.toNat (M - L)
      have hopen : IsOpen {u : unitInterval | 1 - 1 / ((K : ℝ) + 2) < (u : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have htmem : t ∈ {u : unitInterval | 1 - 1 / ((K : ℝ) + 2) < (u : ℝ)} := by
        change 1 - 1 / ((K : ℝ) + 2) < (t : ℝ)
        rw [ht1]
        have : (0 : ℝ) < 1 / ((K : ℝ) + 2) := by positivity
        linarith
      filter_upwards [hopen.mem_nhds htmem] with u hu
      change ray u ∈ U
      dsimp only [ray]
      split_ifs with hu1
      · exact hneg
      · have hu1' : (u : ℝ) ≠ 1 := fun h ↦ hu1 (Subtype.ext h)
        have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr ((unitInterval.le_one u).lt_of_ne hu1')
        have hlt : 1 - (u : ℝ) < 1 / ((K : ℝ) + 2) := by
          change 1 - 1 / ((K : ℝ) + 2) < (u : ℝ) at hu; linarith
        have hK1 : (K : ℝ) ≤ (u : ℝ) / (1 - (u : ℝ)) := by
          rw [le_div_iff₀ h1u]
          have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
          have hmul : (1 - (u : ℝ)) * ((K : ℝ) + 2) < 1 := by
            rwa [lt_div_iff₀ hpos2] at hlt
          nlinarith [unitInterval.nonneg u]
        have hfl : K ≤ ⌊(u : ℝ) / (1 - (u : ℝ))⌋₊ := Nat.le_floor hK1
        have hle : M - (⌊(u : ℝ) / (1 - (u : ℝ))⌋₊ : ℤ) ≤ L := by omega
        dsimp only [zig, seg]
        split_ifs <;> exact hL _ hle _
    · have hopen : IsOpen {u : unitInterval | (u : ℝ) < 1} :=
        isOpen_lt continuous_subtype_val continuous_const
      let f (u : unitInterval) : ℝ := (u : ℝ) / (1 - (u : ℝ))
      have hf : ContinuousAt f t :=
        continuous_subtype_val.continuousAt.div
          (continuous_const.sub continuous_subtype_val).continuousAt (sub_ne_zero.mpr ht1.ne')
      have hf0 : ∀ u : unitInterval, (u : ℝ) < 1 → f u ∈ Ici (0 : ℝ) := fun u hu ↦
        div_nonneg (unitInterval.nonneg u) (sub_pos.mpr hu).le
      have hcomp : ContinuousAt (zig ∘ f) t :=
        (hzig_cont (f t) (hf0 t ht1)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf.tendsto
            (Filter.eventually_of_mem (hopen.mem_nhds ht1) hf0))
      refine hcomp.congr ?_
      filter_upwards [hopen.mem_nhds ht1] with u hu
      have hu1 : u ≠ 1 := fun h ↦ hu.ne (congrArg Subtype.val h)
      simp [ray, f, hu1]
  let startPt : Space d := seg 0 0
  let rayPath : Path startPt .neg :=
    { toFun := ray
      continuous_toFun := hray_cont
      source' := by simp [ray, zig, startPt]
      target' := by simp [ray] }
  have hray_mem (t : unitInterval) : rayPath t ∈ d.lowerTail M := by
    change ray t ∈ d.lowerTail M
    dsimp only [ray]
    split_ifs
    · exact mem_insert _ _
    · dsimp only [zig, seg]
      split_ifs <;>
        exact mem_insert_of_mem _ (mem_iUnion₂.mpr
          ⟨M - ⌊_⌋₊, mem_Iic.mpr (by omega), mem_range_self _⟩)
  have hjoin_start : JoinedIn (d.lowerTail M) startPt .neg := ⟨rayPath, hray_mem⟩
  have hlevel (n : ℤ) (hn : n ≤ M) (y : Y) :
      JoinedIn (d.lowerTail M) (d.chart n y) (d.chart n (if n % 2 = 0 then h₀ else k₀)) := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined y (if n % 2 = 0 then h₀ else k₀)
    exact ⟨γ.map (d.continuous_chart n), fun t ↦
      mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨n, hn, mem_range_self _⟩)⟩
  have hchain (j : ℕ) : JoinedIn (d.lowerTail M) (seg j 0) startPt := by
    induction j with
    | zero => exact JoinedIn.refl (by simpa only [rayPath.source] using hray_mem 0)
    | succ j ih =>
      have hstep : JoinedIn (d.lowerTail M) (seg j 0) (seg j 1) :=
        ⟨⟨⟨seg j, hseg_cont j⟩, rfl, rfl⟩, fun t ↦ by
          dsimp only [seg]
          split_ifs <;>
            exact mem_insert_of_mem _ (mem_iUnion₂.mpr
              ⟨M - j, mem_Iic.mpr (by omega), mem_range_self _⟩)⟩
      rw [hseg_glue j] at hstep
      exact hstep.symm.trans ih
  refine ⟨.neg, mem_insert _ _, fun {x} hx ↦ ?_⟩
  rcases hx with rfl | hx
  · exact JoinedIn.refl (mem_insert _ _)
  · obtain ⟨n, hn, y, rfl⟩ := mem_iUnion₂.mp hx
    have hn' : n ≤ M := mem_Iic.mp hn
    let j : ℕ := Int.toNat (M - n)
    have hnj : M - (j : ℤ) = n := by omega
    have hseg0 : seg j 0 = d.chart n (if n % 2 = 0 then h₀ else k₀) := by
      dsimp only [seg]
      rw [hnj]
      split_ifs <;> simp
    exact ((hlevel n hn' y).trans (hseg0 ▸ hchain j) |>.trans hjoin_start).symm

private theorem isPathConnected_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : (A ∩ B).Nonempty) :
    IsPathConnected (A ∪ B) := by
  obtain ⟨o, hoA, hoB⟩ := hAB
  refine ⟨o, Or.inl hoA, fun {x} hx ↦ ?_⟩
  rcases hx with hxA | hxB
  · exact (hA.joinedIn _ hoA _ hxA).mono subset_union_left
  · exact (hB.joinedIn _ hoB _ hxB).mono subset_union_right

/-- Path-connected levels joined along nonempty loci give a path-connected double Jones space. -/
theorem pathConnectedSpace [PathConnectedSpace Y] (hH : d.H.Nonempty) (hK : d.K.Nonempty) :
    PathConnectedSpace (Space d) := by
  have hup := d.isPathConnected_upperTail hH hK 0
  have hlo := d.isPathConnected_lowerTail hH hK 0
  have h0 : d.chart 0 (Classical.arbitrary Y) ∈ d.upperTail 0 ∩ d.lowerTail 0 :=
    ⟨mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨0, mem_Ici.mpr le_rfl, mem_range_self _⟩),
     mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨0, mem_Iic.mpr le_rfl, mem_range_self _⟩)⟩
  have huniv : d.upperTail 0 ∪ d.lowerTail 0 = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨(_ | _ | ⟨n, y⟩), rfl⟩ := d.surjective_quotient x
    · exact Or.inr (mem_insert _ _)
    · exact Or.inl (mem_insert _ _)
    · by_cases hn : 0 ≤ n
      · exact Or.inl (mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨n, mem_Ici.mpr hn, mem_range_self y⟩))
      · exact Or.inr (mem_insert_of_mem _
          (mem_iUnion₂.mpr ⟨n, mem_Iic.mpr (by omega), mem_range_self y⟩))
  rw [pathConnectedSpace_iff_univ, ← huniv]
  exact isPathConnected_union hup hlo ⟨_, h0⟩

private theorem isOpen_pair_chart_H {m : ℤ} (hm : m % 2 = 0) {V : Set Y}
    (hV : IsOpen V) (hK : Disjoint V d.K) :
    IsOpen (d.chart m '' V ∪ d.chart (m + 1) '' V) := by
  apply d.isOpen_iff.mpr
  refine ⟨fun k ↦ ?_, by simp [chart], by simp [chart]⟩
  have he : d.chart k ⁻¹' (d.chart m '' V ∪ d.chart (m + 1) '' V) =
      if k = m ∨ k = m + 1 then V else ∅ := by
    ext y
    constructor
    · rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
      · obtain ⟨hs, hzy⟩ := Space.point.inj heq
        subst hzy
        have hzK : z ∉ d.K := disjoint_left.mp hK hz
        have hkm : k = m ∨ k = m + 1 := by
          by_cases hzH : z ∈ d.H
          · simp [slot, hzH] at hs; omega
          · simp [slot, hzH, hzK] at hs; omega
        simpa [hkm] using hz
      · obtain ⟨hs, hzy⟩ := Space.point.inj heq
        subst hzy
        have hzK : z ∉ d.K := disjoint_left.mp hK hz
        have hkm : k = m ∨ k = m + 1 := by
          by_cases hzH : z ∈ d.H
          · simp [slot, hzH] at hs; omega
          · simp [slot, hzH, hzK] at hs; omega
        simpa [hkm] using hz
    · split_ifs with hk
      · intro hy
        rcases hk with rfl | rfl
        · exact Or.inl ⟨y, hy, rfl⟩
        · exact Or.inr ⟨y, hy, rfl⟩
      · simp
  rw [he]
  split_ifs
  · exact hV
  · exact isOpen_empty

private theorem isOpen_pair_chart_K {m : ℤ} (hm : m % 2 ≠ 0) {V : Set Y}
    (hV : IsOpen V) (hH : Disjoint V d.H) :
    IsOpen (d.chart m '' V ∪ d.chart (m + 1) '' V) := by
  apply d.isOpen_iff.mpr
  refine ⟨fun k ↦ ?_, by simp [chart], by simp [chart]⟩
  have he : d.chart k ⁻¹' (d.chart m '' V ∪ d.chart (m + 1) '' V) =
      if k = m ∨ k = m + 1 then V else ∅ := by
    ext y
    constructor
    · rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
      · obtain ⟨hs, hzy⟩ := Space.point.inj heq
        subst hzy
        have hzH : z ∉ d.H := disjoint_left.mp hH hz
        have hkm : k = m ∨ k = m + 1 := by
          by_cases hzK : z ∈ d.K
          · simp [slot, hzH, hzK] at hs; omega
          · simp [slot, hzH, hzK] at hs; omega
        simpa [hkm] using hz
      · obtain ⟨hs, hzy⟩ := Space.point.inj heq
        subst hzy
        have hzH : z ∉ d.H := disjoint_left.mp hH hz
        have hkm : k = m ∨ k = m + 1 := by
          by_cases hzK : z ∈ d.K
          · simp [slot, hzH, hzK] at hs; omega
          · simp [slot, hzH, hzK] at hs; omega
        simpa [hkm] using hz
    · split_ifs with hk
      · intro hy
        rcases hk with rfl | rfl
        · exact Or.inl ⟨y, hy, rfl⟩
        · exact Or.inr ⟨y, hy, rfl⟩
      · simp
  rw [he]
  split_ifs
  · exact hV
  · exact isOpen_empty

/-- Path-connected locally path-connected levels give a locally path-connected double Jones
space. -/
theorem locallyPathConnectedSpace [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) : LocallyPathConnectedSpace (Space d) := by
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  obtain ⟨z, rfl⟩ := d.surjective_quotient x
  cases z with
  | neg =>
    obtain ⟨N, hN⟩ := (d.isOpen_iff.mp hO).2.1 hxO
    refine ⟨d.lowerTail N, d.lowerTail_mem_nhds N, d.isPathConnected_lowerTail hH hK N, ?_⟩
    rintro _ (rfl | h)
    · exact hOU hxO
    · obtain ⟨n, hn, y, rfl⟩ := mem_iUnion₂.mp h
      exact hOU (hN n hn y)
  | pos =>
    obtain ⟨N, hN⟩ := (d.isOpen_iff.mp hO).2.2 hxO
    refine ⟨d.upperTail N, d.upperTail_mem_nhds N, d.isPathConnected_upperTail hH hK N, ?_⟩
    rintro _ (rfl | h)
    · exact hOU hxO
    · obtain ⟨n, hn, y, rfl⟩ := mem_iUnion₂.mp h
      exact hOU (hN n hn y)
  | layer n y =>
    change d.chart n y ∈ O at hxO
    by_cases hyH : y ∈ d.H
    · let m : ℤ := 2 * (n / 2)
      have hm : m % 2 = 0 := by omega
      have hchart_eq : d.chart n y = d.chart m y := by
        simp only [chart, slot, hyH, ↓reduceIte, Space.point.injEq, and_true]; omega
      have hchart_eq1 : d.chart m y = d.chart (m + 1) y := d.chart_add_one_of_even hm hyH
      let W : Set Y := (d.chart m ⁻¹' O) ∩ (d.chart (m + 1) ⁻¹' O) ∩ d.Kᶜ
      have hWo : IsOpen W := ((hO.preimage (d.continuous_chart m)).inter
        (hO.preimage (d.continuous_chart (m + 1)))).inter d.closedK.isOpen_compl
      have hyW : y ∈ W := ⟨⟨by change d.chart m y ∈ O; rw [← hchart_eq]; exact hxO,
        by change d.chart (m + 1) y ∈ O; rw [← hchart_eq1, ← hchart_eq]; exact hxO⟩,
        disjoint_left.mp d.disjoint hyH⟩
      obtain ⟨V, ⟨hVnhds, hVpc⟩, hVW⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis y).mem_iff.mp (hWo.mem_nhds hyW)
      have hVint_o : IsOpen (interior V) := isOpen_interior
      have hyVint : y ∈ interior V := mem_interior_iff_mem_nhds.mpr hVnhds
      have hVdisj : Disjoint (interior V) d.K :=
        disjoint_left.mpr fun w hw ↦ (hVW (interior_subset hw)).2
      refine ⟨d.chart m '' V ∪ d.chart (m + 1) '' V, ?_, ?_, ?_⟩
      · refine mem_of_superset
          ((d.isOpen_pair_chart_H hm hVint_o hVdisj).mem_nhds
            (Or.inl ⟨y, hyVint, hchart_eq.symm⟩))
          (union_subset_union (image_mono interior_subset) (image_mono interior_subset))
      · exact isPathConnected_union (hVpc.image (d.continuous_chart m))
          (hVpc.image (d.continuous_chart (m + 1)))
          ⟨d.chart m y, ⟨y, mem_of_mem_nhds hVnhds, rfl⟩,
            ⟨y, mem_of_mem_nhds hVnhds, hchart_eq1.symm⟩⟩
      · rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact hOU (hVW hw).1.1
        · exact hOU (hVW hw).1.2
    · by_cases hyK : y ∈ d.K
      · let m : ℤ := 2 * ((n + 1) / 2) - 1
        have hm : m % 2 ≠ 0 := by omega
        have hchart_eq : d.chart n y = d.chart m y := by
          simp only [chart, slot, hyH, hyK, ↓reduceIte, Space.point.injEq, and_true]; omega
        have hchart_eq1 : d.chart m y = d.chart (m + 1) y := d.chart_add_one_of_odd hm hyK
        let W : Set Y := (d.chart m ⁻¹' O) ∩ (d.chart (m + 1) ⁻¹' O) ∩ d.Hᶜ
        have hWo : IsOpen W := ((hO.preimage (d.continuous_chart m)).inter
          (hO.preimage (d.continuous_chart (m + 1)))).inter d.closedH.isOpen_compl
        have hyW : y ∈ W := ⟨⟨by change d.chart m y ∈ O; rw [← hchart_eq]; exact hxO,
          by change d.chart (m + 1) y ∈ O; rw [← hchart_eq1, ← hchart_eq]; exact hxO⟩, hyH⟩
        obtain ⟨V, ⟨hVnhds, hVpc⟩, hVW⟩ :=
          (LocallyPathConnectedSpace.path_connected_basis y).mem_iff.mp (hWo.mem_nhds hyW)
        have hVdisj : Disjoint (interior V) d.H :=
          disjoint_left.mpr fun w hw ↦ (hVW (interior_subset hw)).2
        refine ⟨d.chart m '' V ∪ d.chart (m + 1) '' V, ?_, ?_, ?_⟩
        · refine mem_of_superset
            ((d.isOpen_pair_chart_K hm isOpen_interior hVdisj).mem_nhds
              (Or.inl ⟨y, mem_interior_iff_mem_nhds.mpr hVnhds, hchart_eq.symm⟩))
            (union_subset_union (image_mono interior_subset) (image_mono interior_subset))
        · exact isPathConnected_union (hVpc.image (d.continuous_chart m))
            (hVpc.image (d.continuous_chart (m + 1)))
            ⟨d.chart m y, ⟨y, mem_of_mem_nhds hVnhds, rfl⟩,
              ⟨y, mem_of_mem_nhds hVnhds, hchart_eq1.symm⟩⟩
        · rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
          · exact hOU (hVW hw).1.1
          · exact hOU (hVW hw).1.2
      · let W : Set Y := (d.chart n ⁻¹' O) ∩ d.Hᶜ ∩ d.Kᶜ
        have hWo : IsOpen W := ((hO.preimage (d.continuous_chart n)).inter
          d.closedH.isOpen_compl).inter d.closedK.isOpen_compl
        have hyW : y ∈ W := ⟨⟨hxO, hyH⟩, hyK⟩
        obtain ⟨V, ⟨hVnhds, hVpc⟩, hVW⟩ :=
          (LocallyPathConnectedSpace.path_connected_basis y).mem_iff.mp (hWo.mem_nhds hyW)
        have hVH : Disjoint (interior V) d.H :=
          disjoint_left.mpr fun w hw ↦ (hVW (interior_subset hw)).1.2
        have hVK : Disjoint (interior V) d.K :=
          disjoint_left.mpr fun w hw ↦ (hVW (interior_subset hw)).2
        refine ⟨d.chart n '' V, ?_, hVpc.image (d.continuous_chart n), ?_⟩
        · refine mem_of_superset
            ((d.isOpen_chart_image isOpen_interior hVH hVK n).mem_nhds
              ⟨y, mem_interior_iff_mem_nhds.mpr hVnhds, rfl⟩)
            (image_mono interior_subset)
        · rintro _ ⟨w, hw, rfl⟩
          exact hOU (hVW hw).1.1

/-! ### Countable metacompactness -/

private theorem countablyMetacompactSpace_of_subsingleton {X : Type*} [TopologicalSpace X]
    [Subsingleton X] : CountablyMetacompactSpace X := by
  refine ⟨fun U _ hUo hU ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x⟩⟩
  · exact ⟨∅, by simp, eq_univ_of_forall fun y ↦ (hE.false y).elim,
      fun y ↦ (hE.false y).elim, by simp⟩
  · obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (hU ▸ mem_univ x : x ∈ ⋃₀ U)
    refine ⟨{u}, fun v hv ↦ (mem_singleton_iff.mp hv) ▸ hUo u hu,
      eq_univ_of_forall fun y ↦ mem_sUnion_of_mem (Subsingleton.elim y x ▸ hxu) (mem_singleton u),
      fun _ ↦ Set.toFinite _, fun v hv ↦ ⟨u, hu, (mem_singleton_iff.mp hv) ▸ subset_rfl⟩⟩

/-- Countable metacompactness passes from the level space to the double Jones space. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace Y] :
    CountablyMetacompactSpace (Space d) := by
  let C : ℕ → Set (Space d)
    | 0 => {.neg}
    | 1 => {.pos}
    | k + 2 => range (d.chart (Equiv.intEquivNat.symm k))
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · rintro (_ | _ | k)
    · exact d.isClosed_singleton_neg
    · exact d.isClosed_singleton_pos
    · exact (d.closedEmbedding_chart _).isClosed_range
  · apply eq_univ_of_forall
    intro x
    obtain ⟨z, rfl⟩ := d.surjective_quotient x
    cases z with
    | neg => exact mem_iUnion.mpr ⟨0, rfl⟩
    | pos => exact mem_iUnion.mpr ⟨1, rfl⟩
    | layer n y =>
      refine mem_iUnion.mpr ⟨Equiv.intEquivNat n + 2, ?_⟩
      change d.chart n y ∈ range (d.chart (Equiv.intEquivNat.symm (Equiv.intEquivNat n)))
      rw [Equiv.symm_apply_apply]
      exact mem_range_self y
  · rintro (_ | _ | k)
    · exact countablyMetacompactSpace_of_subsingleton
    · exact countablyMetacompactSpace_of_subsingleton
    · exact (Homeomorph.countablyMetacompactSpace_iff
        (d.closedEmbedding_chart (Equiv.intEquivNat.symm k)).isEmbedding.toHomeomorph).mp
        inferInstance

/-! ### Functorial maps between double Jones spaces -/

variable {Z : Type*} [TopologicalSpace Z] (e : Data Z)

/-- The label-preserving map induced by a map of level spaces. -/
def map (f : Y → Z) : Space d → Space e
  | .neg => .neg
  | .pos => .pos
  | .point n y => .point n (f y)

/-- Exact preservation of both gluing loci preserves the normalized level label. -/
theorem map_chart (f : Y → Z) (hH : f ⁻¹' e.H = d.H) (hK : f ⁻¹' e.K = d.K)
    (n : ℤ) (y : Y) : d.map e f (d.chart n y) = e.chart n (f y) := by
  have hh : f y ∈ e.H ↔ y ∈ d.H := by change y ∈ f ⁻¹' e.H ↔ _; rw [hH]
  have hk : f y ∈ e.K ↔ y ∈ d.K := by change y ∈ f ⁻¹' e.K ↔ _; rw [hK]
  change Space.point (d.slot n y) (f y) = Space.point (e.slot n (f y)) (f y)
  congr 1
  simp only [slot]
  split_ifs <;> simp_all

/-- A continuous level map preserving both gluing loci gives a continuous map of corkscrews. -/
theorem continuous_map {f : Y → Z} (hf : Continuous f)
    (hH : f ⁻¹' e.H = d.H) (hK : f ⁻¹' e.K = d.K) : Continuous (d.map e f) := by
  apply continuous_def.mpr
  intro U hU
  obtain ⟨hlevel, hneg, hpos⟩ := e.isOpen_iff.mp hU
  apply d.isOpen_iff.mpr
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · have he : d.chart n ⁻¹' (d.map e f ⁻¹' U) = f ⁻¹' (e.chart n ⁻¹' U) := by
      ext y
      simp only [mem_preimage, d.map_chart e f hH hK]
    rw [he]
    exact (hlevel n).preimage hf
  · intro hn
    obtain ⟨N, hN⟩ := hneg hn
    refine ⟨N, fun n hn y ↦ ?_⟩
    change d.map e f (d.chart n y) ∈ U
    rw [d.map_chart e f hH hK]
    exact hN n hn (f y)
  · intro hp
    obtain ⟨N, hN⟩ := hpos hp
    refine ⟨N, fun n hn y ↦ ?_⟩
    change d.map e f (d.chart n y) ∈ U
    rw [d.map_chart e f hH hK]
    exact hN n hn (f y)

/-! ### The deleted double Jones space -/

/-- The open complement of the lower ideal end in the double Jones space. -/
abbrev DeletedSpace (d : Data Y) := ↥({(Space.neg : Space d)}ᶜ : Set _)

namespace DeletedSpace

variable {d}

/-- The surviving upper ideal end of the deleted double Jones space. -/
def pos (d : Data Y) : DeletedSpace d := ⟨.pos, by simp⟩

/-- Inclusion of an integer level into the deleted double Jones space. -/
def chart (d : Data Y) (n : ℤ) (y : Y) : DeletedSpace d :=
  ⟨d.chart n y, by simp [Data.chart]⟩

/-- The canonical inclusion into the full double Jones space is an open embedding. -/
theorem isOpenEmbedding_val (d : Data Y) : IsOpenEmbedding ((↑) : DeletedSpace d → Space d) :=
  d.isClosed_singleton_neg.isOpen_compl.isOpenEmbedding_subtypeVal

/-- Each integer level remains a closed embedded copy of the level space. -/
theorem closedEmbedding_chart (d : Data Y) (n : ℤ) : IsClosedEmbedding (chart d n) :=
  IsClosedEmbedding.of_comp (g := ((↑) : DeletedSpace d → Space d)) .subtypeVal
    (d.closedEmbedding_chart n)

/-- Open sets in the deleted space are detected on all levels and upper tails. -/
theorem isOpen_iff {U : Set (DeletedSpace d)} : IsOpen U ↔
    (∀ n, IsOpen (chart d n ⁻¹' U)) ∧ (pos d ∈ U → ∃ N : ℤ, ∀ n ≥ N, ∀ y, chart d n y ∈ U) := by
  rw [(isOpenEmbedding_val d).isOpen_iff_image_isOpen, d.isOpen_iff]
  have hm (x : DeletedSpace d) : x.val ∈ Subtype.val '' U ↔ x ∈ U :=
    Subtype.val_injective.mem_set_image
  have hn : (Space.neg : Space d) ∉ Subtype.val '' U := by
    rintro ⟨x, _, he⟩
    exact x.property he
  have he (n : ℤ) : d.chart n ⁻¹' Subtype.val '' U = chart d n ⁻¹' U :=
    Set.ext fun y ↦ hm (chart d n y)
  simp only [hn, false_implies, true_and, he]
  exact and_congr_right fun _ ↦ by
    simp_rw [← hm (pos d), ← hm (chart d _ _)]
    rfl

/-- Connected levels joined along nonempty loci give a connected deleted double Jones space. -/
theorem connectedSpace (d : Data Y) [ConnectedSpace Y] (hH : d.H.Nonempty) (hK : d.K.Nonempty) :
    ConnectedSpace (DeletedSpace d) := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨pos d, mem_univ _⟩, ?_⟩
  have hchain := IsPreconnected.iUnion_of_chain
    (fun n ↦ isPreconnected_range (closedEmbedding_chart d n).continuous)
    (fun n ↦ by
      obtain ⟨x, ⟨y, hy⟩, ⟨z, hz⟩⟩ := d.adjacent_ranges_inter hH hK n
      exact ⟨chart d n y, mem_range_self y, z, Subtype.ext (hz.trans hy.symm)⟩)
  have hpos_cl : pos d ∈ closure (⋃ n, range (chart d n)) := by
    classical
    have ht : Tendsto (fun n ↦ chart d n (Classical.arbitrary Y)) atTop (𝓝 (pos d)) := by
      rw [(isOpenEmbedding_val d).isInducing.tendsto_nhds_iff]
      exact d.tendsto_pos (fun _ ↦ Classical.arbitrary Y)
    exact mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun n ↦
      mem_iUnion.mpr ⟨n, mem_range_self _⟩)
  apply hchain.subset_closure (subset_univ _)
  intro x _
  obtain ⟨z, hz⟩ := d.surjective_quotient x.val
  cases z with
  | neg => exact (x.property hz.symm).elim
  | pos =>
    have hx : x = pos d := Subtype.ext hz.symm
    exact hx ▸ hpos_cl
  | layer n y =>
    exact subset_closure (mem_iUnion.mpr ⟨n, y, Subtype.ext hz⟩)

/-- Connected locally connected levels give a locally connected deleted double Jones space. -/
theorem locallyConnectedSpace (d : Data Y) [ConnectedSpace Y] [LocallyConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) : LocallyConnectedSpace (DeletedSpace d) := by
  let _ := d.locallyConnectedSpace hH hK
  exact (isOpenEmbedding_val d).locallyConnectedSpace

/-- Path-connected levels joined along nonempty loci give a path-connected deleted space. -/
theorem pathConnectedSpace (d : Data Y) [PathConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) : PathConnectedSpace (DeletedSpace d) := by
  have hup := d.isPathConnected_upperTail hH hK 0
  have hsub : d.upperTail 0 ⊆ ({Space.neg}ᶜ : Set (Space d)) := by
    rintro _ (rfl | h)
    · simp
    · obtain ⟨n, _, y, rfl⟩ := mem_iUnion₂.mp h
      simp [Data.chart]
  have hjoined_pos (y : Y) : Joined (chart d 0 y) (pos d) := by
    obtain ⟨γ, hγ⟩ := hup.joinedIn _
      (mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨0, mem_Ici.mpr le_rfl, mem_range_self y⟩))
      _ (mem_insert _ _)
    exact ⟨{ toFun := fun t ↦ ⟨γ t, hsub (hγ t)⟩
             continuous_toFun := γ.continuous.subtype_mk _
             source' := Subtype.ext γ.source
             target' := Subtype.ext γ.target }⟩
  have hstep (n : ℤ) : ∃ y z : Y, chart d n y = chart d (n + 1) z := by
    obtain ⟨x, ⟨y, hy⟩, ⟨z, hz⟩⟩ := d.adjacent_ranges_inter hH hK n
    exact ⟨y, z, Subtype.ext (hy.trans hz.symm)⟩
  have hchart_join (n : ℤ) (y : Y) : Joined (chart d n y) (pos d) := by
    have hlevel (m : ℤ) (u v : Y) : Joined (chart d m u) (chart d m v) :=
      (PathConnectedSpace.joined u v).map (closedEmbedding_chart d m).continuous
    induction n using Int.induction_on generalizing y with
    | zero => exact hjoined_pos y
    | succ k ih =>
      obtain ⟨u, v, huv⟩ := hstep k
      exact ((hlevel (k + 1) y v).trans (huv ▸ Joined.refl _)).trans (ih u)
    | pred k ih =>
      obtain ⟨u, v, huv⟩ := hstep (-(k : ℤ) - 1)
      have h1 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by omega
      rw [h1] at huv
      exact ((hlevel _ y u).trans (huv ▸ Joined.refl _)).trans (ih v)
  refine ⟨⟨pos d⟩, fun x z ↦ ?_⟩
  have hto (w : DeletedSpace d) : Joined w (pos d) := by
    obtain ⟨u, hu⟩ := d.surjective_quotient w.val
    cases u with
    | neg => exact (w.property hu.symm).elim
    | pos => exact (Subtype.ext hu.symm : w = pos d) ▸ Joined.refl _
    | layer n y => exact (Subtype.ext hu.symm : w = chart d n y) ▸ hchart_join n y
  exact (hto x).trans (hto z).symm

/-- Path-connected locally path-connected levels give a locally path-connected deleted space. -/
theorem locallyPathConnectedSpace (d : Data Y) [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hH : d.H.Nonempty) (hK : d.K.Nonempty) : LocallyPathConnectedSpace (DeletedSpace d) := by
  let _ := d.locallyPathConnectedSpace hH hK
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  have hO' : IsOpen (Subtype.val '' O : Set (Space d)) :=
    (isOpenEmbedding_val d).isOpenMap O hO
  obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis x.val).mem_iff.mp
      (hO'.mem_nhds ⟨x, hxO, rfl⟩)
  have hVsub : V ⊆ ({Space.neg}ᶜ : Set (Space d)) :=
    hVO.trans (by rintro _ ⟨w, _, rfl⟩; exact w.property)
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hVnhds, ?_, ?_⟩
  · obtain ⟨p, hpV, hpj⟩ := hVpc
    refine ⟨⟨p, hVsub hpV⟩, hpV, fun {q} hq ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hpj hq
    exact ⟨{ toFun := fun t ↦ ⟨γ t, hVsub (hγ t)⟩
             continuous_toFun := γ.continuous.subtype_mk _
             source' := Subtype.ext γ.source
             target' := Subtype.ext γ.target }, hγ⟩
  · intro w hw
    obtain ⟨u, hu, huw⟩ := hVO hw
    exact hOU ((Subtype.ext huw : u = w) ▸ hu)

/-- Countable metacompactness passes from the level space to the deleted double Jones space. -/
theorem countablyMetacompactSpace (d : Data Y) [CountablyMetacompactSpace Y] :
    CountablyMetacompactSpace (DeletedSpace d) := by
  let C : ℕ → Set (DeletedSpace d)
    | 0 => {pos d}
    | k + 1 => range (chart d (Equiv.intEquivNat.symm k))
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · rintro (_ | k)
    · have h : ({pos d} : Set (DeletedSpace d)) = Subtype.val ⁻¹' {Space.pos} := by
        ext x; simp [pos, Subtype.ext_iff]
      change IsClosed ({pos d} : Set (DeletedSpace d))
      rw [h]
      exact d.isClosed_singleton_pos.preimage continuous_subtype_val
    · exact (closedEmbedding_chart d _).isClosed_range
  · apply eq_univ_of_forall
    intro x
    obtain ⟨z, hz⟩ := d.surjective_quotient x.val
    cases z with
    | neg => exact (x.property hz.symm).elim
    | pos => exact mem_iUnion.mpr ⟨0, Subtype.ext hz.symm⟩
    | layer n y =>
      refine mem_iUnion.mpr ⟨Equiv.intEquivNat n + 1, ?_⟩
      change x ∈ range (chart d (Equiv.intEquivNat.symm (Equiv.intEquivNat n)))
      rw [Equiv.symm_apply_apply]
      exact ⟨y, Subtype.ext hz⟩
  · rintro (_ | k)
    · exact countablyMetacompactSpace_of_subsingleton
    · exact (Homeomorph.countablyMetacompactSpace_iff
        (closedEmbedding_chart d (Equiv.intEquivNat.symm k)).isEmbedding.toHomeomorph).mp
        inferInstance

private theorem exists_bump_at_H (d : Data Y) [CompletelyRegularSpace Y] [T2Space Y]
    (n : ℤ) (y : Y) (hyH : y ∈ d.H) (z : DeletedSpace d) (hne : chart d n y ≠ z) :
    ∃ f : C(DeletedSpace d, unitInterval), f (chart d n y) = 1 ∧ f z = 0 := by
  classical
  have hcz : IsClosed ({z} : Set (DeletedSpace d)) := isClosed_singleton
  let k₀ : ℤ := d.slot n y
  let m : ℤ := 2 * k₀
  have hm : m % 2 = 0 := by omega
  have hcm : chart d n y = chart d m y := by
    apply Subtype.ext
    change Space.point (d.slot n y) y = Space.point (d.slot m y) y
    congr 1
    simp only [slot, hyH, ↓reduceIte, k₀, m]
    omega
  have hcm1 : chart d m y = chart d (m + 1) y := Subtype.ext (d.chart_add_one_of_even hm hyH)
  let F : Set Y := d.K ∪ (chart d m ⁻¹' {z}) ∪ (chart d (m + 1) ⁻¹' {z})
  have hFc : IsClosed F :=
    (d.closedK.union (hcz.preimage (closedEmbedding_chart d m).continuous)).union
      (hcz.preimage (closedEmbedding_chart d (m + 1)).continuous)
  have hyF : y ∉ F := by
    rintro ((hK | hm') | hm1')
    · exact disjoint_left.mp d.disjoint hyH hK
    · exact hne (hcm.trans hm')
    · exact hne ((hcm.trans hcm1).trans hm1')
  obtain ⟨g, hg, hgy, hgF⟩ := CompletelyRegularSpace.completely_regular y F hFc hyF
  let fFun (x : DeletedSpace d) : unitInterval := match x.val with
    | .point k w =>
      if w ∈ d.H then (if k = k₀ then σ (g w) else 0)
      else (if k = m ∨ k = m + 1 then σ (g w) else 0)
    | _ => 0
  have hf_chart (j : ℤ) (w : Y) :
      fFun (chart d j w) = if j = m ∨ j = m + 1 then σ (g w) else 0 := by
    change (if w ∈ d.H then (if d.slot j w = k₀ then σ (g w) else 0)
      else (if d.slot j w = m ∨ d.slot j w = m + 1 then σ (g w) else 0)) = _
    by_cases hwH : w ∈ d.H
    · have hiff : d.slot j w = k₀ ↔ j = m ∨ j = m + 1 := by
        simp only [slot, hwH, ↓reduceIte, m]; omega
      simp [hwH, hiff]
    · by_cases hwK : w ∈ d.K
      · have hgw : g w = 1 := hgF (Or.inl (Or.inl hwK))
        simp [hwH, hgw]
      · simp [slot, hwH, hwK]
  have hf_cont : Continuous fFun := by
    refine continuous_def.mpr fun U hU ↦
      isOpen_iff.mpr ⟨fun j ↦ ?_, fun h0 ↦ ⟨m + 2, fun j hj w ↦ ?_⟩⟩
    · have hconst : Continuous (fun w : Y ↦
          if j = m ∨ j = m + 1 then σ (g w) else (0 : unitInterval)) := by
        by_cases hj : j = m ∨ j = m + 1
        · simp only [hj, ↓reduceIte]; exact unitInterval.continuous_symm.comp hg
        · simp only [hj, ↓reduceIte]; exact continuous_const
      have heq : fFun ∘ chart d j = fun w ↦ if j = m ∨ j = m + 1 then σ (g w) else 0 :=
        funext (hf_chart j)
      change IsOpen ((fFun ∘ chart d j) ⁻¹' U)
      rw [heq]
      exact hU.preimage hconst
    · change fFun (chart d j w) ∈ U
      rw [hf_chart]
      have hj' : ¬(j = m ∨ j = m + 1) := by omega
      simpa [hj'] using (show (0 : unitInterval) ∈ U from h0)
  refine ⟨⟨fFun, hf_cont⟩, ?_, ?_⟩
  · change fFun (chart d n y) = 1
    rw [hcm, hf_chart]
    simp [hgy]
  · obtain ⟨u, hu⟩ := d.surjective_quotient z.val
    cases u with
    | neg => exact (z.property hu.symm).elim
    | pos =>
      have hzpos : z = pos d := Subtype.ext hu.symm
      simp [hzpos, fFun, pos]
    | layer j w =>
      have hzj : z = chart d j w := Subtype.ext hu.symm
      change fFun z = 0
      rw [hzj, hf_chart]
      split_ifs with hj
      · rcases hj with rfl | rfl
        · have : g w = 1 := hgF (Or.inl (Or.inr hzj.symm))
          simp [this]
        · have : g w = 1 := hgF (Or.inr hzj.symm)
          simp [this]
      · rfl

private theorem exists_bump_at_K (d : Data Y) [CompletelyRegularSpace Y] [T2Space Y]
    (n : ℤ) (y : Y) (hyH : y ∉ d.H) (hyK : y ∈ d.K)
    (z : DeletedSpace d) (hne : chart d n y ≠ z) :
    ∃ f : C(DeletedSpace d, unitInterval), f (chart d n y) = 1 ∧ f z = 0 := by
  classical
  have hcz : IsClosed ({z} : Set (DeletedSpace d)) := isClosed_singleton
  let k₀ : ℤ := d.slot n y
  let m : ℤ := 2 * k₀ - 1
  have hm : m % 2 ≠ 0 := by omega
  have hcm : chart d n y = chart d m y := by
    apply Subtype.ext
    change Space.point (d.slot n y) y = Space.point (d.slot m y) y
    congr 1
    simp only [slot, hyH, hyK, ↓reduceIte, k₀, m]
    omega
  have hcm1 : chart d m y = chart d (m + 1) y := Subtype.ext (d.chart_add_one_of_odd hm hyK)
  let F : Set Y := d.H ∪ (chart d m ⁻¹' {z}) ∪ (chart d (m + 1) ⁻¹' {z})
  have hFc : IsClosed F :=
    (d.closedH.union (hcz.preimage (closedEmbedding_chart d m).continuous)).union
      (hcz.preimage (closedEmbedding_chart d (m + 1)).continuous)
  have hyF : y ∉ F := by
    rintro ((hH' | hm') | hm1')
    · exact hyH hH'
    · exact hne (hcm.trans hm')
    · exact hne ((hcm.trans hcm1).trans hm1')
  obtain ⟨g, hg, hgy, hgF⟩ := CompletelyRegularSpace.completely_regular y F hFc hyF
  let fFun (x : DeletedSpace d) : unitInterval := match x.val with
    | .point k w =>
      if w ∈ d.K then (if k = k₀ then σ (g w) else 0)
      else (if k = m ∨ k = m + 1 then σ (g w) else 0)
    | _ => 0
  have hf_chart (j : ℤ) (w : Y) :
      fFun (chart d j w) = if j = m ∨ j = m + 1 then σ (g w) else 0 := by
    change (if w ∈ d.K then (if d.slot j w = k₀ then σ (g w) else 0)
      else (if d.slot j w = m ∨ d.slot j w = m + 1 then σ (g w) else 0)) = _
    by_cases hwK : w ∈ d.K
    · have hwH : w ∉ d.H := disjoint_right.mp d.disjoint hwK
      have hiff : d.slot j w = k₀ ↔ j = m ∨ j = m + 1 := by
        simp only [slot, hwH, hwK, ↓reduceIte, m]; omega
      simp [hwK, hiff]
    · by_cases hwH : w ∈ d.H
      · have hgw : g w = 1 := hgF (Or.inl (Or.inl hwH))
        simp [hwK, hgw]
      · simp [slot, hwH, hwK]
  have hf_cont : Continuous fFun := by
    refine continuous_def.mpr fun U hU ↦
      isOpen_iff.mpr ⟨fun j ↦ ?_, fun h0 ↦ ⟨m + 2, fun j hj w ↦ ?_⟩⟩
    · have hconst : Continuous (fun w : Y ↦
          if j = m ∨ j = m + 1 then σ (g w) else (0 : unitInterval)) := by
        by_cases hj : j = m ∨ j = m + 1
        · simp only [hj, ↓reduceIte]; exact unitInterval.continuous_symm.comp hg
        · simp only [hj, ↓reduceIte]; exact continuous_const
      have heq : fFun ∘ chart d j = fun w ↦ if j = m ∨ j = m + 1 then σ (g w) else 0 :=
        funext (hf_chart j)
      change IsOpen ((fFun ∘ chart d j) ⁻¹' U)
      rw [heq]
      exact hU.preimage hconst
    · change fFun (chart d j w) ∈ U
      rw [hf_chart]
      have hj' : ¬(j = m ∨ j = m + 1) := by omega
      simpa [hj'] using (show (0 : unitInterval) ∈ U from h0)
  refine ⟨⟨fFun, hf_cont⟩, ?_, ?_⟩
  · change fFun (chart d n y) = 1
    rw [hcm, hf_chart]
    simp [hgy]
  · obtain ⟨u, hu⟩ := d.surjective_quotient z.val
    cases u with
    | neg => exact (z.property hu.symm).elim
    | pos =>
      have hzpos : z = pos d := Subtype.ext hu.symm
      simp [hzpos, fFun, pos]
    | layer j w =>
      have hzj : z = chart d j w := Subtype.ext hu.symm
      change fFun z = 0
      rw [hzj, hf_chart]
      split_ifs with hj
      · rcases hj with rfl | rfl
        · have : g w = 1 := hgF (Or.inl (Or.inr hzj.symm))
          simp [this]
        · have : g w = 1 := hgF (Or.inr hzj.symm)
          simp [this]
      · rfl

private theorem exists_bump_at_plain (d : Data Y) [CompletelyRegularSpace Y] [T2Space Y]
    (n : ℤ) (y : Y) (hyH : y ∉ d.H) (hyK : y ∉ d.K)
    (z : DeletedSpace d) (hne : chart d n y ≠ z) :
    ∃ f : C(DeletedSpace d, unitInterval), f (chart d n y) = 1 ∧ f z = 0 := by
  classical
  have hcz : IsClosed ({z} : Set (DeletedSpace d)) := isClosed_singleton
  let F : Set Y := d.H ∪ d.K ∪ (chart d n ⁻¹' {z})
  have hFc : IsClosed F :=
    (d.closedH.union d.closedK).union (hcz.preimage (closedEmbedding_chart d n).continuous)
  have hyF : y ∉ F := by
    rintro ((hH' | hK') | hn')
    · exact hyH hH'
    · exact hyK hK'
    · exact hne hn'
  obtain ⟨g, hg, hgy, hgF⟩ := CompletelyRegularSpace.completely_regular y F hFc hyF
  let fFun (x : DeletedSpace d) : unitInterval := match x.val with
    | .point k w => if k = n then σ (g w) else 0
    | _ => 0
  have hf_chart (j : ℤ) (w : Y) :
      fFun (chart d j w) = if j = n then σ (g w) else 0 := by
    change (if d.slot j w = n then σ (g w) else 0) = _
    by_cases hwH : w ∈ d.H
    · have hgw : g w = 1 := hgF (Or.inl (Or.inl hwH))
      simp [hgw]
    · by_cases hwK : w ∈ d.K
      · have hgw : g w = 1 := hgF (Or.inl (Or.inr hwK))
        simp [hgw]
      · simp [slot, hwH, hwK]
  have hf_cont : Continuous fFun := by
    refine continuous_def.mpr fun U hU ↦
      isOpen_iff.mpr ⟨fun j ↦ ?_, fun h0 ↦ ⟨n + 1, fun j hj w ↦ ?_⟩⟩
    · have hconst :
          Continuous (fun w : Y ↦ if j = n then σ (g w) else (0 : unitInterval)) := by
        by_cases hj : j = n
        · simp only [hj, ↓reduceIte]; exact unitInterval.continuous_symm.comp hg
        · simp only [hj, ↓reduceIte]; exact continuous_const
      have heq : fFun ∘ chart d j = fun w ↦ if j = n then σ (g w) else 0 :=
        funext (hf_chart j)
      change IsOpen ((fFun ∘ chart d j) ⁻¹' U)
      rw [heq]
      exact hU.preimage hconst
    · change fFun (chart d j w) ∈ U
      rw [hf_chart]
      have hj' : j ≠ n := by omega
      simpa [hj'] using (show (0 : unitInterval) ∈ U from h0)
  refine ⟨⟨fFun, hf_cont⟩, ?_, ?_⟩
  · change fFun (chart d n y) = 1
    rw [hf_chart]
    simp [hgy]
  · obtain ⟨u, hu⟩ := d.surjective_quotient z.val
    cases u with
    | neg => exact (z.property hu.symm).elim
    | pos =>
      have hzpos : z = pos d := Subtype.ext hu.symm
      simp [hzpos, fFun, pos]
    | layer j w =>
      have hzj : z = chart d j w := Subtype.ext hu.symm
      change fFun z = 0
      rw [hzj, hf_chart]
      split_ifs with hj
      · subst hj
        have : g w = 1 := hgF (Or.inr hzj.symm)
        simp [this]
      · rfl

/-- Separating an ordinary point of the deleted space from any distinct point via a bump
supported on at most two adjacent levels. -/
theorem exists_bump_at_chart (d : Data Y) [CompletelyRegularSpace Y] [T2Space Y]
    (n : ℤ) (y : Y) (z : DeletedSpace d) (hne : chart d n y ≠ z) :
    ∃ f : C(DeletedSpace d, unitInterval), f (chart d n y) = 1 ∧ f z = 0 := by
  by_cases hyH : y ∈ d.H
  · exact exists_bump_at_H d n y hyH z hne
  · by_cases hyK : y ∈ d.K
    · exact exists_bump_at_K d n y hyH hyK z hne
    · exact exists_bump_at_plain d n y hyH hyK z hne

/-- When the level space is completely regular and Hausdorff, the deleted double Jones space
is functionally Hausdorff. -/
theorem functionallyHausdorffSpace (d : Data Y) [CompletelyRegularSpace Y] [T2Space Y] :
    FunctionallyHausdorffSpace (DeletedSpace d) := by
  refine ⟨fun x z hxz ↦ ?_⟩
  have hord (a b : DeletedSpace d) (hap : a ≠ pos d) (hab : a ≠ b) :
      ∃ f : C(DeletedSpace d, unitInterval), f a = 1 ∧ f b = 0 := by
    obtain ⟨u, hu⟩ := d.surjective_quotient a.val
    cases u with
    | neg => exact (a.property hu.symm).elim
    | pos => exact (hap (Subtype.ext hu.symm)).elim
    | layer n y =>
      have ha : a = chart d n y := Subtype.ext hu.symm
      rw [ha] at hab ⊢
      exact exists_bump_at_chart d n y b hab
  by_cases hxp : x = pos d
  · obtain ⟨f, hfz, hfx⟩ := hord z x (hxp ▸ hxz.symm) hxz.symm
    exact ⟨f, hfx, hfz⟩
  · obtain ⟨f, hfx, hfz⟩ := hord x z hxp hxz
    exact ⟨⟨fun w ↦ σ (f w), unitInterval.continuous_symm.comp f.continuous⟩,
      by simp [hfx], by simp [hfz]⟩

/-- If every continuous `[0, 1]`-valued function on the full double Jones space agrees at the two
ends, then the deleted space is not completely regular. -/
theorem not_completelyRegularSpace (d : Data Y) [T2Space (Space d)]
    (h_eq : ∀ f : C(Space d, unitInterval), f .neg = f .pos) :
    ¬CompletelyRegularSpace (DeletedSpace d) := by
  classical
  intro h
  obtain ⟨U, V, hu, hv, hU, hV, hd⟩ := t2_separation
    (show (Space.neg : Space d) ≠ .pos by intro h; cases h)
  obtain ⟨f, hf, hfp, hfo⟩ := h.completely_regular_isOpen (pos d)
    (Subtype.val ⁻¹' V) (hv.preimage continuous_subtype_val) hV
  let F (x : Space d) : unitInterval :=
    if hx : x ≠ .neg then f ⟨x, hx⟩ else 1
  have hF (x : DeletedSpace d) : F x.val = f x := by
    simp [F, (show x.val ≠ .neg from x.property)]
  have hFU : EqOn F 1 U := by
    intro x hx
    by_cases hn : x = .neg
    · simp [F, hn]
    · exact (hF ⟨x, hn⟩).trans (hfo (show x ∉ V from disjoint_left.mp hd hx))
  have hFD : ContinuousOn F ({Space.neg}ᶜ : Set (Space d)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr (fun x ↦ (hF x).symm)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x = .neg
    · exact ((continuousOn_congr hFU).mpr continuousOn_const).continuousAt (hu.mem_nhds (hx ▸ hU))
    · exact hFD.continuousAt (d.isClosed_singleton_neg.isOpen_compl.mem_nhds hx)
  have eq := h_eq ⟨F, hFc⟩
  rw [show (⟨F, hFc⟩ : C(Space d, unitInterval)) .neg = 1 by simp [F],
      show (⟨F, hFc⟩ : C(Space d, unitInterval)) .pos = 0 from (hF (pos d)).trans hfp] at eq
  exact one_ne_zero eq

end DeletedSpace

end TopologyByExample.DoubleJones.Data
