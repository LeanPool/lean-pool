/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.ExtremallyDisconnected
public import LeanPool.TopologyByExample.Theorems.SmallClasses

/-!
# The single ultrafilter space

Let `F` be an ultrafilter on `ℕ`. The single ultrafilter space
`TopologyByExample.SingleUltrafilter F` is `ℕ` with one extra point `p`
(`SingleUltrafilter.point`): every natural number is isolated, and the neighbourhoods of `p` are
the sets containing `p` whose trace on `ℕ` belongs to `F`. Its topology is `nhdsAdjoint p F'`, where
`F'` is the image of `F` under the inclusion of `ℕ`.

When `F` is free (`(F : Filter ℕ) ≤ cofinite`), the space is the subspace of the Stone–Čech
compactification `Ultrafilter ℕ` consisting of the principal ultrafilters and `F`
(`SingleUltrafilter.isEmbedding_toUltrafilter`). Every value is proved for an arbitrary free
ultrafilter, then stated for the particular free ultrafilter `Filter.hyperfilter ℕ`.

## Main definitions

* `TopologyByExample.SingleUltrafilter F`: the space, a type synonym for `Option ℕ`.
* `TopologyByExample.SingleUltrafilter.nat`, `TopologyByExample.SingleUltrafilter.point`: its
  points.
* `TopologyByExample.SingleUltrafilter.toUltrafilter`: the map to `Ultrafilter ℕ`.

## Main results

* `TopologyByExample.exists_infinite_subset_notMem`: an infinite set has an infinite subset outside
  any given ultrafilter.

For every ultrafilter `F`:

* `TopologyByExample.SingleUltrafilter.isOpen_iff`: the open sets.
* `TopologyByExample.SingleUltrafilter.almostDiscreteSpace`: only `p` is not isolated.
* `TopologyByExample.SingleUltrafilter.extremallyDisconnected`;
* `TopologyByExample.SingleUltrafilter.anticompactSpace`: every compact set is finite.

For every free ultrafilter `F`:

* `TopologyByExample.SingleUltrafilter.totallySeparatedSpace`;
* `TopologyByExample.SingleUltrafilter.not_weaklyLocallyCompactSpace`;
* `TopologyByExample.SingleUltrafilter.isEmbedding_toUltrafilter`: the space is a subspace of
  `Ultrafilter ℕ`.

The statements at `Filter.hyperfilter ℕ` carry the suffix `_hyperfilter`.

## References

* [L. A. Steen and J. A. Seebach, *Counterexamples in Topology*][steen-seebach], Example 114.

## Tags

ultrafilter, Stone–Čech compactification, extremally disconnected, counterexample

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

/-- Every infinite set `A` has an infinite subset that does not belong to a given ultrafilter:
split `A` into two disjoint infinite sets; they cannot both belong to it. -/
theorem exists_infinite_subset_notMem {α : Type*} {A : Set α} (hA : A.Infinite)
    (u : Ultrafilter α) : ∃ B ⊆ A, B.Infinite ∧ B ∉ u := by
  set e : ℕ → α := fun k ↦ hA.natEmbedding A k
  have he : Function.Injective e := fun a b h ↦ (hA.natEmbedding A).injective (Subtype.ext h)
  have heA (k : ℕ) : e k ∈ A := (hA.natEmbedding A k).property
  -- The images of the even and of the odd numbers are disjoint, so one of them is not in `u`.
  set E := range fun k ↦ e (2 * k)
  set O := range fun k ↦ e (2 * k + 1)
  have hE : E.Infinite := infinite_range_of_injective fun a b h ↦ by
    have := he h; omega
  have hO : O.Infinite := infinite_range_of_injective fun a b h ↦ by
    have := he h; omega
  by_cases hEu : E ∈ u
  · refine ⟨O, ?_, hO, fun hOu ↦ u.empty_notMem ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact heA _
    · have hEO : E ∩ O = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
        have := he hb; omega
      exact hEO ▸ inter_mem hEu hOu
  · refine ⟨E, ?_, hE, hEu⟩
    rintro _ ⟨k, rfl⟩
    exact heA _

/-- The single ultrafilter space of an ultrafilter `F` on `ℕ`: `ℕ` together with one new point,
every natural number isolated, the neighbourhoods of the new point being the sets containing it
whose trace on `ℕ` lies in `F`. -/
def SingleUltrafilter (_F : Ultrafilter ℕ) : Type := Option ℕ

namespace SingleUltrafilter

variable {F : Ultrafilter ℕ}

/-- The identity equivalence between the single ultrafilter space and `Option ℕ`. -/
def equivOption (F : Ultrafilter ℕ) : SingleUltrafilter F ≃ Option ℕ := Equiv.refl _

/-- The single ultrafilter space is countable. -/
instance : Countable (SingleUltrafilter F) := inferInstanceAs (Countable (Option ℕ))

/-- The natural number `n` as a point of the single ultrafilter space. -/
def nat (F : Ultrafilter ℕ) (n : ℕ) : SingleUltrafilter F := (equivOption F).symm (some n)

/-- The point of the single ultrafilter space that is not a natural number. -/
def point (F : Ultrafilter ℕ) : SingleUltrafilter F := (equivOption F).symm none

/-- Distinct natural numbers are distinct points. -/
theorem nat_injective : Function.Injective (nat F) := Option.some_injective ℕ

/-- No natural number is the point `point F`. -/
theorem nat_ne_point (n : ℕ) : nat F n ≠ point F := Option.some_ne_none n

/-- Every point is `point F` or a natural number. -/
theorem eq_point_or_exists_nat (x : SingleUltrafilter F) : x = point F ∨ ∃ n, x = nat F n := by
  rcases x with _ | n
  exacts [Or.inl rfl, Or.inr ⟨n, rfl⟩]

/-- The topology of the single ultrafilter space: the natural numbers are isolated, and the
neighbourhood filter of `point F` is `pure (point F) ⊔ map (nat F) F`. -/
instance : TopologicalSpace (SingleUltrafilter F) := nhdsAdjoint (point F) (map (nat F) F)

/-- A set is open if and only if, when it contains `point F`, its trace on `ℕ` lies in `F`. -/
theorem isOpen_iff {s : Set (SingleUltrafilter F)} :
    IsOpen s ↔ (point F ∈ s → nat F ⁻¹' s ∈ F) :=
  Iff.rfl

/-- The neighbourhood filter of `point F`. -/
theorem nhds_point : 𝓝 (point F) = pure (point F) ⊔ map (nat F) F :=
  nhds_nhdsAdjoint_same _ _

/-- Every point other than `point F` is isolated. -/
theorem isOpen_singleton_of_ne {x : SingleUltrafilter F} (hx : x ≠ point F) : IsOpen {x} :=
  isOpen_singleton_nhdsAdjoint _ hx

/-- Every natural number is isolated. -/
theorem isOpen_singleton_nat (n : ℕ) : IsOpen {nat F n} :=
  isOpen_singleton_of_ne (nat_ne_point n)

/-- The point `point F` is not isolated. -/
theorem not_isOpen_singleton_point : ¬IsOpen {point F} := fun h ↦ by
  have : nat F ⁻¹' {point F} = ∅ := eq_empty_of_forall_notMem fun n hn ↦ nat_ne_point n hn
  exact F.empty_notMem (this ▸ isOpen_iff.1 h rfl)

/-- The single ultrafilter space is almost discrete: `point F` is its only non-isolated point. -/
theorem almostDiscreteSpace : AlmostDiscreteSpace (SingleUltrafilter F) :=
  ⟨⟨point F, not_isOpen_singleton_point, fun _ ↦ isOpen_singleton_of_ne⟩⟩

/-- A set whose trace on `ℕ` is not in `F` is closed. -/
theorem isClosed_of_preimage_notMem {s : Set (SingleUltrafilter F)} (hs : nat F ⁻¹' s ∉ F) :
    IsClosed s :=
  ⟨isOpen_iff.2 fun _ ↦ by rwa [preimage_compl, Ultrafilter.compl_mem_iff_notMem]⟩

/-- The single ultrafilter space is extremally disconnected, for every ultrafilter `F`. If the
trace of an open set `U` on `ℕ` lies in `F`, so does the trace of its closure, which is therefore
open; otherwise `U` is closed. -/
theorem extremallyDisconnected : ExtremallyDisconnected (SingleUltrafilter F) := by
  refine ⟨fun U hU ↦ ?_⟩
  by_cases h : nat F ⁻¹' U ∈ F
  · exact isOpen_iff.2 fun _ ↦ mem_of_superset h (preimage_mono subset_closure)
  · rwa [(isClosed_of_preimage_notMem h).closure_eq]

/-- The set of natural numbers is discrete. -/
theorem isDiscrete_compl_point : IsDiscrete ({point F}ᶜ : Set (SingleUltrafilter F)) :=
  isDiscrete_iff_forall_mem_exists_isOpen.2 fun y hy ↦
    ⟨{y}, isOpen_singleton_of_ne hy, inter_eq_left.2 (singleton_subset_iff.2 hy)⟩

/-! ### Free ultrafilters -/

section Free

variable (hF : (F : Filter ℕ) ≤ cofinite)
include hF

/-- For a free ultrafilter, no finite set of natural numbers lies in `F`. -/
theorem notMem_of_finite {s : Set ℕ} (hs : s.Finite) : s ∉ F := fun h ↦
  F.compl_notMem_iff.2 h (hF hs.compl_mem_cofinite)

/-- For a free ultrafilter, every natural number is closed (and open). -/
theorem isClopen_singleton_of_ne {x : SingleUltrafilter F} (hx : x ≠ point F) : IsClopen {x} := by
  refine ⟨isClosed_of_preimage_notMem (notMem_of_finite hF ?_), isOpen_singleton_of_ne hx⟩
  exact (subsingleton_singleton.preimage nat_injective).finite

/-- For a free ultrafilter, the single ultrafilter space is totally separated: the natural numbers
are clopen points. -/
theorem totallySeparatedSpace : TotallySeparatedSpace (SingleUltrafilter F) := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy ↦ ?_
  by_cases hx : x = point F
  · have hy : y ≠ point F := hx ▸ hxy.symm
    exact ⟨{y}ᶜ, (isClopen_singleton_of_ne hF hy).compl, hxy, by simp⟩
  · exact ⟨{x}, isClopen_singleton_of_ne hF hx, rfl, hxy.symm⟩

omit hF in
/-- Every compact subset of the single ultrafilter space is finite. If a
set `K` contains infinitely many natural numbers, split them into two disjoint infinite sets; one
of them is not in `F`, so it is closed, and it is discrete, so it is not compact. -/
theorem anticompactSpace : AnticompactSpace (SingleUltrafilter F) := by
  refine ⟨fun K hK ↦ ?_⟩
  by_contra hKi
  set A := nat F ⁻¹' K
  have hA : A.Infinite := by
    refine fun hfin ↦ hKi ((hfin.image (nat F)).insert (point F) |>.subset fun x hx ↦ ?_)
    rcases eq_point_or_exists_nat x with rfl | ⟨n, rfl⟩
    exacts [mem_insert _ _, mem_insert_of_mem _ ⟨n, hx, rfl⟩]
  obtain ⟨B, hBA, hBi, hBF⟩ := exists_infinite_subset_notMem hA F
  set D := nat F '' B
  have hD : IsClosed D :=
    isClosed_of_preimage_notMem (by rwa [preimage_image_eq _ nat_injective])
  have hDK : D ⊆ K := by
    rintro _ ⟨n, hn, rfl⟩
    exact hBA hn
  have hDp : D ⊆ {point F}ᶜ := by
    rintro _ ⟨n, -, rfl⟩
    exact nat_ne_point n
  exact (hBi.image nat_injective.injOn)
    ((hK.of_isClosed_subset hD hDK).finite (isDiscrete_compl_point.mono hDp))

/-- For a free ultrafilter, the single ultrafilter space is not weakly locally compact: a compact
neighbourhood of `point F` would be finite, but its trace on `ℕ` lies in `F`. -/
theorem not_weaklyLocallyCompactSpace : ¬WeaklyLocallyCompactSpace (SingleUltrafilter F) := by
  intro _
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (point F)
  rw [nhds_point] at hKn
  have hfin := anticompactSpace.finite_of_isCompact K hK
  exact notMem_of_finite hF (hfin.preimage nat_injective.injOn) (mem_map.1 hKn.2)

/-! ### The single ultrafilter space as a subspace of `βℕ` -/

omit hF in
/-- The map from the single ultrafilter space to the space of ultrafilters on `ℕ`: `n` goes to
the principal ultrafilter at `n`, and `point F` to `F`. -/
def toUltrafilter (F : Ultrafilter ℕ) (x : SingleUltrafilter F) : Ultrafilter ℕ :=
  Option.elim ((equivOption F) x) F pure

omit hF in
/-- A natural number goes to its principal ultrafilter. -/
theorem toUltrafilter_nat (n : ℕ) : toUltrafilter F (nat F n) = pure n := rfl

omit hF in
/-- The point `point F` goes to `F`. -/
theorem toUltrafilter_point : toUltrafilter F (point F) = F := rfl

omit hF in
/-- The map to the space of ultrafilters is continuous. -/
theorem continuous_toUltrafilter : Continuous (toUltrafilter F) := by
  refine ultrafilterBasis_is_basis.continuous_iff.2 ?_
  rintro _ ⟨s, rfl⟩
  exact isOpen_iff.2 fun h ↦ h

/-- For a free ultrafilter `F`, the single ultrafilter space is homeomorphic to its image in the
space of ultrafilters on `ℕ`: the subspace of the principal ultrafilters and `F`. -/
theorem isEmbedding_toUltrafilter : Topology.IsEmbedding (toUltrafilter F) := by
  have hpure (n : ℕ) : toUltrafilter F (point F) ≠ pure n := fun h ↦
    notMem_of_finite hF (finite_singleton n) (by
      rw [toUltrafilter_point] at h
      rw [h]
      exact Ultrafilter.mem_pure.2 rfl)
  refine ⟨Topology.isInducing_iff_nhds.2 fun x ↦ le_antisymm ?_ ?_, fun x y h ↦ ?_⟩
  · exact (continuous_toUltrafilter.tendsto x).le_comap
  · rcases eq_point_or_exists_nat x with rfl | ⟨n, rfl⟩
    · intro s hs
      rw [nhds_point] at hs
      refine ⟨{u | nat F ⁻¹' s ∈ u}, (ultrafilter_isOpen_basic _).mem_nhds hs.2, ?_⟩
      intro y hy
      rcases eq_point_or_exists_nat y with rfl | ⟨m, rfl⟩
      · exact hs.1
      · exact hy
    · intro s hs
      refine ⟨{u | {n} ∈ u}, (ultrafilter_isOpen_basic _).mem_nhds
        (Ultrafilter.mem_pure.2 rfl), ?_⟩
      intro y hy
      rcases eq_point_or_exists_nat y with rfl | ⟨m, rfl⟩
      · exact absurd hy (notMem_of_finite hF (finite_singleton n))
      · have : m = n := Ultrafilter.mem_pure.1 hy
        subst this
        exact mem_of_mem_nhds hs
  · rcases eq_point_or_exists_nat x with rfl | ⟨m, rfl⟩ <;>
      rcases eq_point_or_exists_nat y with rfl | ⟨n, rfl⟩
    · rfl
    · exact absurd h (hpure n)
    · exact absurd h.symm (hpure m)
    · exact congrArg _ (Ultrafilter.pure_injective h)

end Free

/-! ### The space at the hyperfilter -/

/-- The single ultrafilter space of the hyperfilter is totally separated. -/
theorem totallySeparatedSpace_hyperfilter :
    TotallySeparatedSpace (SingleUltrafilter (hyperfilter ℕ)) :=
  totallySeparatedSpace hyperfilter_le_cofinite

/-- The single ultrafilter space of the hyperfilter is extremally disconnected. -/
theorem extremallyDisconnected_hyperfilter :
    ExtremallyDisconnected (SingleUltrafilter (hyperfilter ℕ)) :=
  extremallyDisconnected

/-- The single ultrafilter space of the hyperfilter is almost discrete. -/
theorem almostDiscreteSpace_hyperfilter :
    AlmostDiscreteSpace (SingleUltrafilter (hyperfilter ℕ)) :=
  almostDiscreteSpace

/-- The single ultrafilter space of the hyperfilter is anticompact. -/
theorem anticompactSpace_hyperfilter : AnticompactSpace (SingleUltrafilter (hyperfilter ℕ)) :=
  anticompactSpace

/-- The single ultrafilter space of the hyperfilter is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace_hyperfilter :
    ¬WeaklyLocallyCompactSpace (SingleUltrafilter (hyperfilter ℕ)) :=
  not_weaklyLocallyCompactSpace hyperfilter_le_cofinite

/-- The single ultrafilter space of the hyperfilter embeds in the space of ultrafilters on `ℕ`. -/
theorem isEmbedding_toUltrafilter_hyperfilter :
    Topology.IsEmbedding (toUltrafilter (hyperfilter ℕ)) :=
  isEmbedding_toUltrafilter hyperfilter_le_cofinite

end SingleUltrafilter

end TopologyByExample
