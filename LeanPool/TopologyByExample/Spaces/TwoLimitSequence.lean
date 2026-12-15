/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Hausdorff
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# A convergent sequence with two limits

In this file we define `TopologyByExample.TwoLimitSequence`, the natural numbers together with two
extra points `lim false` and `lim true`. Each natural number is isolated, and a basic neighbourhood
of `lim i` is `lim i` together with all natural numbers from some point on. So the sequence of
natural numbers converges to both extra points, and any two neighbourhoods of the two limits meet:
the space is not Hausdorff, and every continuous map to a Hausdorff space identifies the two limits.
It is the one-point compactification of a countable discrete space with its point at infinity
doubled.

Points are closed, so the space is T₁. Each natural number is a clopen singleton, and the two limits
can be separated by open sets inside the set of limits; so a connected subset has at most one
point, and the space is totally disconnected. It is compact (the union of the sequence and one limit
is compact, and one point remains) and countable, with countable neighbourhood bases, so it is
second countable.

## Main definitions

* `TopologyByExample.TwoLimitSequence`: the space.
* `TopologyByExample.TwoLimitSequence.limNhd`: the basic neighbourhoods of the limits.

## Main statements

* `TopologyByExample.TwoLimitSequence.isOpen_iff`,
  `TopologyByExample.TwoLimitSequence.hasBasis_nhds_lim`,
  `TopologyByExample.TwoLimitSequence.nhds_nat`: open sets and neighbourhoods.
* Instances: `Countable`, `FirstCountableTopology`, `T1Space`, `CompactSpace`,
  `TotallyDisconnectedSpace`.
* `TopologyByExample.TwoLimitSequence.secondCountableTopology`: the space is second countable.
* `TopologyByExample.TwoLimitSequence.tendsto_nat`: the sequence converges to both limits.
* `TopologyByExample.TwoLimitSequence.not_t2Space`: the space is not Hausdorff.
* `TopologyByExample.TwoLimitSequence.eq_of_continuous`: a continuous map to a Hausdorff space
  takes the same value at the two limits.

## Tags

convergent sequence, two limits, T₁, not Hausdorff, totally disconnected, counterexample

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-- The points of a convergent sequence with two limits: the natural numbers and two limits. -/
inductive TwoLimitSequence : Type
  /-- The terms of the sequence. -/
  | nat (n : ℕ)
  /-- The two limits. -/
  | lim (i : Bool)
  deriving DecidableEq

namespace TwoLimitSequence

/-- An encoding of the points, used to show that there are countably many. -/
def encode : TwoLimitSequence → ℕ ⊕ Bool
  | nat n => .inl n
  | lim i => .inr i

/-- The encoding of the points is injective. -/
theorem encode_injective : Function.Injective encode := by
  rintro (_ | _) (_ | _) h <;> simp_all [encode]

/-- The space is countable. -/
instance instCountable : Countable TwoLimitSequence := encode_injective.countable

/-- No term of the sequence is a limit. -/
@[simp] theorem nat_ne_lim (n : ℕ) (i : Bool) : nat n ≠ lim i := nofun

/-- The terms of the sequence are distinct. -/
theorem nat_injective : Function.Injective nat := fun _ _ h ↦ nat.inj h

/-- A set is open if, whenever it contains a limit, it contains all large natural numbers. -/
instance instTopologicalSpace : TopologicalSpace TwoLimitSequence where
  IsOpen U := ∀ i, lim i ∈ U → ∀ᶠ n in atTop, nat n ∈ U
  isOpen_univ := by simp
  isOpen_inter s t hs ht i hi := (hs i hi.1).and (ht i hi.2)
  isOpen_sUnion S hS i := fun ⟨t, ht, hi⟩ ↦ ((hS t ht) i hi).mono fun _ h ↦ ⟨t, ht, h⟩

/-- The open sets of the space, by definition. -/
theorem isOpen_iff {U : Set TwoLimitSequence} :
    IsOpen U ↔ ∀ i, lim i ∈ U → ∀ᶠ n in atTop, nat n ∈ U :=
  Iff.rfl

/-- The basic neighbourhood of `lim i`: the limit together with all `nat n` with `N ≤ n`. -/
def limNhd (i : Bool) (N : ℕ) : Set TwoLimitSequence :=
  {x | match x with
    | nat n => N ≤ n
    | lim j => j = i}

/-- The terms of the sequence in `limNhd i N` are those from `N` on. -/
@[simp] theorem nat_mem_limNhd {i : Bool} {N n : ℕ} : nat n ∈ limNhd i N ↔ N ≤ n := Iff.rfl

/-- The only limit in `limNhd i N` is `lim i`. -/
@[simp] theorem lim_mem_limNhd {i j : Bool} {N : ℕ} : lim j ∈ limNhd i N ↔ j = i := Iff.rfl

/-- The basic neighbourhoods of the limits are open. -/
theorem isOpen_limNhd (i : Bool) (N : ℕ) : IsOpen (limNhd i N) := fun _ _ ↦
  eventually_ge_atTop N

/-- The basic neighbourhoods of `lim i` form a base of its neighbourhoods. -/
theorem hasBasis_nhds_lim (i : Bool) : (𝓝 (lim i)).HasBasis (fun _ ↦ True) (limNhd i) := by
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨N, _, hN⟩ ↦
    mem_of_superset ((isOpen_limNhd i N).mem_nhds rfl) hN⟩⟩
  obtain ⟨U, hUt, hU, hiU⟩ := mem_nhds_iff.1 ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hU i hiU)
  refine ⟨N, trivial, fun x hx ↦ hUt ?_⟩
  cases x with
  | nat n => exact hN n hx
  | lim j => exact (show j = i from hx) ▸ hiU

/-- The terms of the sequence are isolated. -/
theorem isOpen_singleton_nat (n : ℕ) : IsOpen ({nat n} : Set TwoLimitSequence) := by
  rintro i ⟨⟩

/-- The neighbourhoods of a term of the sequence are the sets containing it. -/
theorem nhds_nat (n : ℕ) : 𝓝 (nat n) = pure (nat n) :=
  isOpen_singleton_iff_nhds_eq_pure _ |>.1 (isOpen_singleton_nat n)

/-- The sequence converges to both limits. -/
theorem tendsto_nat (i : Bool) : Tendsto nat atTop (𝓝 (lim i)) :=
  (hasBasis_nhds_lim i).tendsto_right_iff.2 fun N _ ↦ eventually_ge_atTop N

/-- The space is first countable. -/
instance instFirstCountableTopology : FirstCountableTopology TwoLimitSequence where
  nhds_generated_countable
    | nat n => by rw [nhds_nat]; infer_instance
    | lim i => (hasBasis_nhds_lim i).isCountablyGenerated

/-- The space is second countable: it is countable and first countable. -/
theorem secondCountableTopology : SecondCountableTopology TwoLimitSequence := inferInstance

/-- Points are closed: the space is T₁. -/
instance instT1Space : T1Space TwoLimitSequence where
  t1 x := by
    rw [← isOpen_compl_iff]
    intro i _
    cases x with
    | nat k => exact (eventually_ne_atTop k).mono fun n hn h ↦ hn (nat.inj h)
    | lim j => exact Eventually.of_forall fun n h ↦ nat_ne_lim n j h

/-- The space is compact: the sequence with one limit is compact, and one point remains. -/
instance instCompactSpace : CompactSpace TwoLimitSequence where
  isCompact_univ := by
    have : (univ : Set TwoLimitSequence) = insert (lim false) (range nat) ∪ {lim true} := by
      ext (_ | (_ | _)) <;> simp
    rw [this]
    exact (tendsto_nat false).isCompact_insert_range.union isCompact_singleton

/-- The terms of the sequence are clopen singletons. -/
theorem isClopen_singleton_nat (n : ℕ) : IsClopen ({nat n} : Set TwoLimitSequence) :=
  ⟨isClosed_singleton, isOpen_singleton_nat n⟩

/-- A preconnected set containing a term of the sequence contains nothing else. -/
theorem subset_singleton_of_isPreconnected {t : Set TwoLimitSequence} (ht : IsPreconnected t)
    {n : ℕ} (hn : nat n ∈ t) : t ⊆ {nat n} :=
  ht.subset_isClopen (isClopen_singleton_nat n) ⟨nat n, hn, rfl⟩

/-- The space is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace TwoLimitSequence where
  isTotallyDisconnected_univ t _ ht := by
    intro x hx y hy
    cases x with
    | nat n => exact (subset_singleton_of_isPreconnected ht hx hy).symm
    | lim i =>
      cases y with
      | nat n => exact subset_singleton_of_isPreconnected ht hy hx
      | lim j =>
        by_contra hij
        have hij : i ≠ j := fun h ↦ hij (h ▸ rfl)
        obtain ⟨z, hzt, hzi, hzj⟩ := ht (limNhd i 0) (limNhd j 0) (isOpen_limNhd i 0)
          (isOpen_limNhd j 0)
          (fun z _ ↦ by
            cases z with
            | nat n => simp
            | lim k =>
              simp only [mem_union, lim_mem_limNhd]
              cases i <;> cases j <;> cases k <;> simp_all)
          ⟨lim i, hx, rfl⟩ ⟨lim j, hy, rfl⟩
        cases z with
        | nat n => exact nat_ne_lim n i (subset_singleton_of_isPreconnected ht hzt hx).symm
        | lim k => exact hij ((show k = i from hzi).symm.trans hzj)

/-- Two neighbourhoods of the two limits meet. -/
theorem nonempty_inter {U V : Set TwoLimitSequence} (hU : U ∈ 𝓝 (lim false))
    (hV : V ∈ 𝓝 (lim true)) : (U ∩ V).Nonempty :=
  let ⟨n, h⟩ :=
    (((tendsto_nat false).eventually_mem hU).and ((tendsto_nat true).eventually_mem hV)).exists
  ⟨nat n, h⟩

/-- The space is not Hausdorff: the two limits cannot be separated. -/
theorem not_t2Space : ¬T2Space TwoLimitSequence := fun _ ↦ by
  obtain ⟨U, V, hU, hV, hfU, htV, hUV⟩ := t2_separation (x := lim false) (y := lim true) (by simp)
  exact (nonempty_inter (hU.mem_nhds hfU) (hV.mem_nhds htV)).ne_empty hUV.inter_eq

/-- Every continuous map from the space to a Hausdorff space takes the same value at the two
limits. -/
theorem eq_of_continuous {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : TwoLimitSequence → Y}
    (hf : Continuous f) : f (lim false) = f (lim true) :=
  tendsto_nhds_unique ((hf.tendsto _).comp (tendsto_nat false))
    ((hf.tendsto _).comp (tendsto_nat true))

end TwoLimitSequence

end TopologyByExample

namespace TopologyByExample

open Set Filter Topology TopologicalSpace Function
open scoped NNReal

/-! ### The convergent sequence with two limits -/

namespace TwoLimitSequence

/-- A term of the sequence in the closure of a set lies in the set. -/
theorem nat_mem_of_mem_closure {s : Set TwoLimitSequence} {n : ℕ} (h : nat n ∈ closure s) :
    nat n ∈ s := by
  obtain ⟨_, rfl, hx⟩ := mem_closure_iff.1 h _ (isOpen_singleton_nat n) rfl
  exact hx

/-- An open set containing all large terms of the sequence has both limits in its closure. -/
theorem lim_mem_closure {s : Set TwoLimitSequence} (h : ∀ᶠ n in atTop, nat n ∈ s) (i : Bool) :
    lim i ∈ closure s :=
  mem_closure_of_tendsto (tendsto_nat i) h

/-- The convergent sequence with two limits is not semiregular: a regular open set containing one
limit contains all large terms, so its closure contains a neighbourhood of the other limit. -/
theorem not_semiregularSpace : ¬SemiregularSpace TwoLimitSequence := by
  intro h
  rw [semiregularSpace_iff_isRegularOpen] at h
  obtain ⟨V, hV, hfV, hVU⟩ := h.isOpen_iff.1 (isOpen_limNhd false 0) (lim false) rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hV.isOpen false hfV)
  have hsub : limNhd true N ⊆ closure V := by
    rintro (n | j) hx
    · exact subset_closure (hN n hx)
    · rw [show j = true from hx]
      exact lim_mem_closure (eventually_atTop.2 ⟨N, hN⟩) true
  have hmem : lim true ∈ V := by
    rw [← hV]
    exact interior_maximal hsub (isOpen_limNhd true N) rfl
  exact absurd (hVU hmem) (by simp)

/-- The convergent sequence with two limits is not extremally disconnected: the closure of the open
set of even terms contains the limits but no odd term, so it is not open. -/
theorem not_extremallyDisconnected : ¬ExtremallyDisconnected TwoLimitSequence := by
  intro h
  set E : Set TwoLimitSequence := range fun n ↦ nat (2 * n)
  have hE : IsOpen E := isOpen_iff.2 fun i ⟨n, hn⟩ ↦ by cases hn
  have hlim : lim false ∈ closure E :=
    (mem_closure_iff_nhds_basis (hasBasis_nhds_lim false)).2 fun N _ ↦
      ⟨nat (2 * N), ⟨N, rfl⟩, by simp; omega⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.open_closure E hE) false hlim)
  obtain ⟨n, hn⟩ := nat_mem_of_mem_closure (hN (2 * N + 1) (by omega))
  have := nat.inj hn
  omega

/-- The convergent sequence with two limits is scattered: a nonempty set contains an isolated term
of the sequence, or else a limit, isolated in it by `limNhd i 0`. -/
instance instScatteredSpace : ScatteredSpace TwoLimitSequence := by
  refine scatteredSpace_iff_exists_isolated.2 fun s hs ↦ ?_
  by_cases hnat : ∃ n, nat n ∈ s
  · obtain ⟨n, h⟩ := hnat
    exact ⟨_, h, _, (isOpen_singleton_nat n).mem_nhds rfl, inter_subset_left⟩
  push Not at hnat
  obtain ⟨x, hx⟩ := hs
  rcases x with n | i
  · exact absurd hx (hnat n)
  · refine ⟨_, hx, _, (isOpen_limNhd i 0).mem_nhds rfl, ?_⟩
    rintro (n | j) ⟨hy, hy'⟩
    · exact absurd hy' (hnat n)
    · rw [show j = i from hy]
      rfl

end TwoLimitSequence

end TopologyByExample
