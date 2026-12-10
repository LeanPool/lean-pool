/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Normality of the countable power of the Franklin–Rajagopalan space

The countable power `ℕ → FranklinRajagopalan` of the Franklin–Rajagopalan space is normal, in ZFC,
and hence so is its sum with the one-point compactification of the rational sequence topology.

Write `X` for the space and `αX` for its one-point compactification, which is compact Hausdorff.
Two disjoint closed sets `A` and `B` of `X^ℕ` have disjoint closures in the compact Hausdorff
space `(αX)^ℕ`; disjoint neighbourhoods of these closures then restrict to disjoint neighbourhoods
of `A` and `B`. Let `p` lie in both closures, and for an index `δ` let `fill p (index δ)` be `p`
with each coordinate `∞` replaced by `δ`. Each `fill p (index δ)` misses `A` or misses `B`, so,
since the indices form an uncountable regular cardinal, it misses one of them, say `A`, for
stationary many `δ`. For each such `δ` a basic neighbourhood of `fill p (index δ)` misses `A`.
Its shape is described by finitely many coordinates `j < N` and, at each, a lower bound below the
coordinate and a finite set of natural numbers. Let `ρ` bound the countably many indices among
the coordinates of `p`. After restricting to `δ > ρ`, every lower bound is below `δ`, so is
regressive, and by Fodor's lemma (pressing down one coordinate at a time) the shape is the same
for stationary many `δ`, a set `E`. Raising the lower bounds to one index `γ` and enlarging the
finite sets to one finite set `F`, the key lemma gives a compact set `K` such that every point
whose coordinates `j < N` with `p j = ∞` avoid `K` has all those coordinates in `basic γ δ F` for
one `δ ∈ E`. So a point of `X^ℕ` whose coordinates `j < N` avoid `K` where `p j = ∞`, and lie in
the fixed basic neighbourhoods of `p j` at the other `j < N`, lies in the neighbourhood of
`fill p (index δ)` chosen for that `δ`, which misses `A`. These two conditions describe a
neighbourhood of `p` in `(αX)^ℕ`, so `p` is not in the closure of the image of `A`.

The key lemma is combinatorial: for a cofinal set `E` of indices, an index `γ` and finite sets `F`
and `T` of natural numbers, there is a compact set `K` such that every point whose coordinates in
`T` avoid `K` has all of them in `basic γ δ F` for some `δ ∈ E`. Otherwise there is a sequence of
counterexamples whose sets of natural values on `T` are pairwise disjoint. The tower property
selects an infinite set of these counterexamples on which, at each coordinate of `T`, the natural
values lie in one `cotower d`, and the countable boundedness of the indices then produces a
`δ ∈ E` that works for all but finitely many members of this infinite set.

## Main statements

* `TopologyByExample.FranklinRajagopalan.exists_isCompact_forall_exists_mem_basic`: the key
  lemma.
* `TopologyByExample.FranklinRajagopalan.notMem_closure_image_of_isStationary`: a point of the
  power of the one-point compactification outside the closure of a closed set.
* `TopologyByExample.FranklinRajagopalanPower.instNormalSpace`: the countable power is normal.
* `TopologyByExample.FranklinRajagopalanPower.normalSpace_sum_onePoint`: its sum with the
  one-point compactification of the rational sequence topology is normal.

## Implementation notes

The neighbourhoods of all points are described uniformly by `nbhdSet x (g, F)`, so that the
shape of a basic neighbourhood of a point of the power is a natural number `N` and a function
`ℕ → WithBot Index × Finset ℕ`. Fodor's lemma is
`exists_isStationary_preimage_singleton`, for the instance
`TopologyByExample.FranklinRajagopalan.instIsRegularCardinalOrderIndex`.

## Tags

Franklin–Rajagopalan space, countable power, normal, stationary set, pressing down, Fodor

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/
@[expose] public noncomputable section

open Set Filter Topology Order Cardinal Function
open scoped TopologyByExample OnePoint

namespace TopologyByExample.FranklinRajagopalan

/-! ### Stationary sets of indices -/

/-- The indices form a regular cardinal: the order type of `towerLength.ToType` is the initial
ordinal of its cofinality. -/
instance instIsRegularCardinalOrderIndex : IsRegularCardinalOrder Index where
  type_lt_le_ord_cof := by
    rw [Ordinal.type_toType, Ordinal.cof_toType, ord_cof_towerLength]

/-- The cofinality of the indices is uncountable. -/
theorem aleph0_lt_cof_index : ℵ₀ < Order.cof Index := by
  rw [Ordinal.cof_toType, ← towerNumber_eq_cof]
  exact aleph0_lt_towerNumber

/-- A stationary set of indices remains stationary above any index. -/
theorem isStationary_inter_Ioi {S : Set Index} (hS : IsStationary S) (a : Index) :
    IsStationary (S ∩ Ioi a) := by
  intro t ht
  obtain ⟨x, hxS, hx⟩ := hS (IsClub.inter aleph0_lt_cof_index.ne' (isClub_Ioi a) ht)
  exact ⟨x, ⟨hxS, hx.1⟩, hx.2⟩

/-- A function from a stationary set of indices to a countable type is constant on a stationary
subset. -/
theorem exists_isStationary_inter_preimage_singleton_of_countable {β : Type*} [Countable β]
    {S : Set Index} (hS : IsStationary S) (f : Index → β) :
    ∃ b, IsStationary (S ∩ f ⁻¹' {b}) := by
  have hU : S = ⋃ b, S ∩ f ⁻¹' {b} := by
    ext x
    simp
  rw [hU] at hS
  exact (isStationary_iUnion_iff_of_countable aleph0_lt_cof_index.ne').1 hS

/-- **Fodor's lemma for lower bounds**: a regressive function from a stationary set of indices to
`WithBot Index` is constant on a stationary subset. -/
theorem exists_isStationary_inter_preimage_singleton_withBot {S : Set Index}
    (hS : IsStationary S) {f : Index → WithBot Index} (hf : ∀ δ ∈ S, f δ < δ) :
    ∃ a, IsStationary (S ∩ f ⁻¹' {a}) := by
  have hU : S = (S ∩ f ⁻¹' {⊥}) ∪ (S ∩ {δ | f δ ≠ ⊥}) := by
    ext x
    by_cases h : f x = ⊥ <;> simp [h]
  rw [hU, isStationary_union_iff aleph0_lt_cof_index.ne'] at hS
  rcases hS with h | h
  · exact ⟨⊥, h⟩
  · let g : Index → Index := fun δ ↦ (f δ).unbotD δ
    have hg {δ : Index} (hδ : f δ ≠ ⊥) : (g δ : WithBot Index) = f δ := by
      obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hδ
      simp [g, ← ha]
    obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton (f := g) aleph0_lt_cof_index.ne' h
      fun δ hδ ↦ by
        rw [← WithBot.coe_lt_coe, hg hδ.2]
        exact hf δ hδ.1
    refine ⟨a, ha.mono ?_⟩
    rintro δ ⟨⟨hδS, hδ⟩, hδa⟩
    refine ⟨hδS, ?_⟩
    simp only [mem_preimage, mem_singleton_iff] at hδa ⊢
    rw [← hg hδ, hδa]

/-- A function from a stationary set of indices to pairs of a regressive lower bound and a
finite set of natural numbers is constant on a stationary subset. -/
theorem exists_isStationary_inter_preimage_singleton_prod {S : Set Index}
    (hS : IsStationary S) {f : Index → WithBot Index × Finset ℕ} (hf : ∀ δ ∈ S, (f δ).1 < δ) :
    ∃ a, IsStationary (S ∩ f ⁻¹' {a}) := by
  obtain ⟨g, hg⟩ := exists_isStationary_inter_preimage_singleton_withBot hS
    (f := fun δ ↦ (f δ).1) hf
  obtain ⟨F, hF⟩ := exists_isStationary_inter_preimage_singleton_of_countable hg
    fun δ ↦ (f δ).2
  refine ⟨(g, F), hF.mono ?_⟩
  rintro δ ⟨⟨hδS, h₁⟩, h₂⟩
  exact ⟨hδS, Prod.ext h₁ h₂⟩

/-- **Iterated pressing down**: finitely many coordinates, each a regressive lower bound and a
finite set of natural numbers, are simultaneously constant on a stationary subset. -/
theorem exists_isStationary_forall_lt_eq {S : Set Index} (hS : IsStationary S)
    (c : Index → ℕ → WithBot Index × Finset ℕ) (N : ℕ)
    (hc : ∀ δ ∈ S, ∀ j < N, (c δ j).1 < δ) :
    ∃ c₀ : ℕ → WithBot Index × Finset ℕ, ∃ E ⊆ S, IsStationary E ∧
      ∀ δ ∈ E, ∀ j < N, c δ j = c₀ j := by
  induction N with
  | zero => exact ⟨fun _ ↦ (⊥, ∅), S, subset_rfl, hS, by simp⟩
  | succ N ih =>
    obtain ⟨c₀, E, hES, hE, hEc⟩ := ih fun δ hδ j hj ↦ hc δ hδ j (by omega)
    obtain ⟨a, ha⟩ := exists_isStationary_inter_preimage_singleton_prod hE
      (f := fun δ ↦ c δ N) fun δ hδ ↦ hc δ (hES hδ) N (by omega)
    refine ⟨Function.update c₀ N a, E ∩ (fun δ ↦ c δ N) ⁻¹' {a}, fun δ hδ ↦ hES hδ.1, ha,
      fun δ hδ j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne hj.ne]
      exact hEc δ hδ.1 j hj
    · rw [Function.update_self]
      exact hδ.2

/-! ### A uniform neighbourhood basis -/

/-- A uniform family of basic neighbourhoods of the points of the space, indexed by a lower bound
and a finite set of natural numbers: `{nat n}` at a natural number, and `basic g i F` at an
index `i`. -/
def nbhdSet : FranklinRajagopalan → WithBot Index × Finset ℕ → Set FranklinRajagopalan
  | Sum.inl n, _ => {nat n}
  | Sum.inr i, p => basic p.1 i p.2

/-- The admissible parameters of `nbhdSet`: only `(⊥, ∅)` at a natural number, and a lower bound
below the index at an index. -/
def nbhdPred : FranklinRajagopalan → WithBot Index × Finset ℕ → Prop
  | Sum.inl _, p => p = (⊥, ∅)
  | Sum.inr i, p => p.1 < i

/-- The basic neighbourhoods of a natural number are its singleton. -/
@[simp]
theorem nbhdSet_nat (n : ℕ) (p : WithBot Index × Finset ℕ) : nbhdSet (nat n) p = {nat n} :=
  rfl

/-- The basic neighbourhoods of an index are the sets `basic`. -/
@[simp]
theorem nbhdSet_index (i : Index) (p : WithBot Index × Finset ℕ) :
    nbhdSet (index i) p = basic p.1 i p.2 :=
  rfl

/-- The only admissible parameter at a natural number is `(⊥, ∅)`. -/
@[simp]
theorem nbhdPred_nat (n : ℕ) (p : WithBot Index × Finset ℕ) :
    nbhdPred (nat n) p ↔ p = (⊥, ∅) :=
  Iff.rfl

/-- A parameter is admissible at an index when its lower bound is below the index. -/
@[simp]
theorem nbhdPred_index (i : Index) (p : WithBot Index × Finset ℕ) :
    nbhdPred (index i) p ↔ p.1 < i :=
  Iff.rfl

/-- The sets `nbhdSet x p` with `nbhdPred x p` form a neighbourhood basis at `x`. -/
theorem hasBasis_nhds_nbhdSet (x : FranklinRajagopalan) :
    (𝓝 x).HasBasis (nbhdPred x) (nbhdSet x) := by
  cases x with
  | nat n =>
    rw [nhds_nat]
    exact ⟨fun t ↦ by simp⟩
  | index i => exact hasBasis_nhds_index i

/-- `(⊥, ∅)` is an admissible parameter at every point. -/
theorem nbhdPred_bot_empty (x : FranklinRajagopalan) : nbhdPred x (⊥, ∅) := by
  cases x with
  | nat n => simp
  | index i => simp

/-- A point lies in its basic neighbourhoods. -/
theorem mem_nbhdSet_self {x : FranklinRajagopalan} {p : WithBot Index × Finset ℕ}
    (hp : nbhdPred x p) : x ∈ nbhdSet x p :=
  mem_of_mem_nhds ((hasBasis_nhds_nbhdSet x).mem_of_mem hp)

/-- The basic neighbourhoods are open. -/
theorem isOpen_nbhdSet (x : FranklinRajagopalan) (p : WithBot Index × Finset ℕ) :
    IsOpen (nbhdSet x p) := by
  cases x with
  | nat n => exact isOpen_singleton_nat n
  | index i => exact isOpen_basic _ _ _

/-- Raising the lower bound of a basic set to an index `γ`, and removing finitely many more
natural numbers, gives a smaller basic set, at every index. -/
theorem basic_subset_basic {g : WithBot Index} {γ : Index} (hg : g ≤ γ) {F F' : Finset ℕ}
    (hF : F ⊆ F') (hF' : lowCotower g \ cotower γ ⊆ F') (i : Index) :
    basic γ i F' ⊆ basic g i F := by
  intro x hx
  cases x with
  | nat n =>
    simp only [nat_mem_basic, lowCotower_coe] at hx ⊢
    refine ⟨hx.1, fun hn ↦ hx.2.2 (hF' ⟨hn, hx.2.1⟩), fun hn ↦ hx.2.2 (hF hn)⟩
  | index j =>
    simp only [index_mem_basic] at hx ⊢
    exact ⟨hg.trans_lt hx.1, hx.2⟩

/-- A point outside `downSet γ` and outside the natural numbers in `F` lies in `basic γ δ F` if,
when it is a natural number, it lies in `cotower δ` and, when it is an index, it is at most `δ`. -/
theorem mem_basic_of_notMem_downSet {x : FranklinRajagopalan} {γ δ : Index} {F : Finset ℕ}
    (hγ : x ∉ downSet γ) (hF : x ∉ nat '' ↑F) (hnat : ∀ n, x = nat n → n ∈ cotower δ)
    (hindex : ∀ i, x = index i → i ≤ δ) : x ∈ basic γ δ F := by
  cases x with
  | nat n =>
    simp only [nat_mem_downSet] at hγ
    simp only [nat_mem_basic, lowCotower_coe]
    exact ⟨hnat n rfl, hγ, fun hnF ↦ hF ⟨n, hnF, rfl⟩⟩
  | index i =>
    simp only [index_mem_downSet, not_le] at hγ
    exact index_mem_basic.2 ⟨WithBot.coe_lt_coe.2 hγ, hindex i rfl⟩

/-! ### The key lemma -/

/-- The natural number that a point is, as a finite set: `{n}` at `nat n`, empty at an index. -/
def natFinset : FranklinRajagopalan → Finset ℕ
  | Sum.inl n => {n}
  | Sum.inr _ => ∅

/-- `natFinset x` contains `n` exactly when `x = nat n`. -/
@[simp]
theorem mem_natFinset {x : FranklinRajagopalan} {n : ℕ} : n ∈ natFinset x ↔ x = nat n := by
  cases x with
  | nat m => simp [natFinset, eq_comm]
  | index i => simp [natFinset]

/-- If the sets `P i` are pairwise disjoint, only finitely many of them meet a finite set. -/
theorem finite_setOf_exists_mem_of_pairwise_disjoint {ι α : Type*} {P : ι → Set α}
    (hP : Pairwise (Disjoint on P)) {Z : Set α} (hZ : Z.Finite) :
    {i | ∃ a ∈ Z, a ∈ P i}.Finite := by
  refine (hZ.biUnion fun n _ ↦ (?_ : Set.Subsingleton {k | n ∈ P k}).finite).subset ?_
  · intro k hk l hl
    by_contra h
    exact Set.disjoint_left.1 (hP h) hk hl
  · rintro k ⟨n, hn, hk⟩
    exact mem_biUnion hn hk

/-- Given pairwise disjoint sets `R k` of at most one natural number each, every infinite set of
`k` has an infinite subset on which all `R k` lie in one `cotower d`. -/
theorem exists_infinite_subset_cotower {R : ℕ → Set ℕ} (hR : ∀ k, (R k).Subsingleton)
    (hRd : Pairwise (Disjoint on R)) {K : Set ℕ} (hK : K.Infinite) :
    ∃ K' ⊆ K, K'.Infinite ∧ ∃ d, ∀ k ∈ K', R k ⊆ cotower d := by
  by_cases hU : (⋃ k ∈ K, R k).Finite
  · have hfin := finite_setOf_exists_mem_of_pairwise_disjoint hRd hU
    refine ⟨K \ {k | ∃ n ∈ ⋃ k ∈ K, R k, n ∈ R k}, sdiff_subset, hK.sdiff hfin,
      Classical.arbitrary _, fun k hk n hn ↦ ?_⟩
    exact absurd ⟨n, mem_biUnion hk.1 hn, hn⟩ hk.2
  · obtain ⟨d, hd⟩ := exists_infinite_inter_cotower hU
    refine ⟨{k ∈ K | (R k ∩ cotower d).Nonempty}, sep_subset _ _, fun hfin ↦ ?_, d, ?_⟩
    · refine hd ((hfin.biUnion fun k _ ↦ (hR k).finite).subset ?_)
      rintro n ⟨hn, hnd⟩
      obtain ⟨k, hk, hnk⟩ := mem_iUnion₂.1 hn
      exact mem_biUnion ⟨hk, n, hnk, hnd⟩ hnk
    · rintro k ⟨-, m, hm, hmd⟩ n hn
      rwa [hR k hn hm]

/-- The finitely many coordinate version of `exists_infinite_subset_cotower`. -/
theorem exists_infinite_forall_subset_cotower {ι : Type*} (T : Finset ι) {R : ι → ℕ → Set ℕ}
    (hR : ∀ j ∈ T, ∀ k, (R j k).Subsingleton) (hRd : ∀ j ∈ T, Pairwise (Disjoint on R j))
    {K : Set ℕ} (hK : K.Infinite) :
    ∃ K' ⊆ K, K'.Infinite ∧ ∀ j ∈ T, ∃ d, ∀ k ∈ K', R j k ⊆ cotower d := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨K, subset_rfl, hK, by simp⟩
  | insert a T ha ih =>
    obtain ⟨K₁, hK₁, hK₁i, h₁⟩ := ih (fun j hj ↦ hR j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ hRd j (Finset.mem_insert_of_mem hj)
    obtain ⟨K₂, hK₂, hK₂i, d, hd⟩ := exists_infinite_subset_cotower
      (hR a (Finset.mem_insert_self a T)) (hRd a (Finset.mem_insert_self a T)) hK₁i
    refine ⟨K₂, hK₂.trans hK₁, hK₂i, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨d, hd⟩
    · obtain ⟨d', hd'⟩ := h₁ j hj
      exact ⟨d', fun k hk ↦ hd' k (hK₂ hk)⟩

/-- If `v s` is disjoint from `s` for every finite set `s`, some sequence of finite sets `M k` has
the sets `v (M k)` pairwise disjoint: take `M (k + 1) = M k ∪ v (M k)`. -/
private theorem exists_pairwise_disjoint_of_disjoint_self {α : Type*}
    (v : Finset α → Finset α) (hv : ∀ s, Disjoint (v s) s) :
    ∃ M : ℕ → Finset α, Pairwise (Disjoint on fun k ↦ (v (M k) : Set α)) := by
  classical
  let M : ℕ → Finset α := fun k ↦ Nat.rec ∅ (fun _ s ↦ s ∪ v s) k
  have hMsucc (k : ℕ) : M (k + 1) = M k ∪ v (M k) := rfl
  have hMmono : Monotone M := monotone_nat_of_le_succ fun k ↦ by
    rw [hMsucc]
    exact Finset.subset_union_left
  have key {k l : ℕ} (h : k < l) : Disjoint (v (M k) : Set α) (v (M l)) := by
    rw [Finset.disjoint_coe]
    refine Disjoint.mono_left ?_ (hv (M l)).symm
    calc v (M k) ⊆ M (k + 1) := by
          rw [hMsucc]
          exact Finset.subset_union_right
      _ ⊆ M l := hMmono h
  refine ⟨M, fun k l hkl ↦ ?_⟩
  rcases lt_or_gt_of_ne hkl with h | h
  · exact key h
  · exact (key h).symm

/-- **The key lemma**, combinatorial form. Let `E` be a cofinal set of indices, `γ` an index and
`F`, `T` finite sets of natural numbers. There is a finite set `M` of natural numbers such that
every `x : ℕ → FranklinRajagopalan` whose coordinates in `T` avoid `downSet γ` and the natural
numbers in `F ∪ M` has, for some `δ ∈ E`, all its coordinates in `T` in `basic γ δ F`.

Otherwise there is a sequence of counterexamples whose sets of natural values on `T` are pairwise
disjoint. Their index values are bounded by some `ρ`; an infinite set `K'` of terms can be selected
on which, at each coordinate in `T`, the natural values lie in one `cotower d`; and for `δ ∈ E`
above `ρ` and these `d`, all but finitely many members of `K'` have their natural values on `T`
in `cotower δ`, so are not counterexamples for `δ`. -/
theorem exists_finset_forall_exists_mem_basic {E : Set Index} (hE : IsCofinal E) (γ : Index)
    (F T : Finset ℕ) :
    ∃ M : Finset ℕ, ∀ x : ℕ → FranklinRajagopalan,
      (∀ j ∈ T, x j ∉ downSet γ ∧ x j ∉ nat '' ↑(F ∪ M)) →
        ∃ δ ∈ E, ∀ j ∈ T, x j ∈ basic γ δ F := by
  classical
  by_contra! hcon
  choose f hf hbad using hcon
  let natvals : (ℕ → FranklinRajagopalan) → Finset ℕ := fun x ↦ T.biUnion fun j ↦ natFinset (x j)
  have hmem {x : ℕ → FranklinRajagopalan} {n : ℕ} : n ∈ natvals x ↔ ∃ j ∈ T, x j = nat n := by
    simp [natvals]
  -- counterexamples `f (M k)` with pairwise disjoint natural values on `T`
  obtain ⟨M, hpair⟩ := exists_pairwise_disjoint_of_disjoint_self (fun s ↦ natvals (f s))
    fun s ↦ Finset.disjoint_left.2 fun n hn hns ↦ by
      obtain ⟨j, hj, hjn⟩ := hmem.1 hn
      exact (hf s j hj).2 ⟨n, Finset.mem_union_right _ hns, hjn.symm⟩
  obtain ⟨ρ, hρ⟩ := exists_forall_lt_of_countable_towerLength
    (s := ⋃ k, ⋃ j, {i | f (M k) j = index i})
    (countable_iUnion fun k ↦ countable_iUnion fun j ↦
      Set.Subsingleton.countable fun a ha b hb ↦ index_injective (ha.symm.trans hb))
  obtain ⟨K', -, hK'i, hK'⟩ := exists_infinite_forall_subset_cotower T
    (R := fun j k ↦ {n | f (M k) j = nat n})
    (fun j _ k a ha b hb ↦ nat_injective (ha.symm.trans hb))
    (fun j hj k l hkl ↦ Disjoint.mono (fun n hn ↦ hmem.2 ⟨j, hj, hn⟩)
      (fun n hn ↦ hmem.2 ⟨j, hj, hn⟩) (hpair hkl))
    infinite_univ
  choose! d hd using hK'
  obtain ⟨β, hβ⟩ := exists_forall_lt_of_countable_towerLength (s := insert ρ (d '' T))
    ((T.finite_toSet.image d).insert ρ).countable
  obtain ⟨δ, hδE, hβδ⟩ := hE β
  set Z := ⋃ j ∈ T, (cotower (d j) \ cotower δ) with hZ
  have hZf : Z.Finite := T.finite_toSet.biUnion fun j hj ↦
    cotower_almostSubset ((hβ _ (mem_insert_of_mem _ (mem_image_of_mem d hj))).le.trans hβδ)
  have hexc := finite_setOf_exists_mem_of_pairwise_disjoint hpair hZf
  -- a member of `K'` outside the finitely many exceptions is not a counterexample for `δ`
  obtain ⟨k, hkK', hkexc⟩ := (hK'i.sdiff hexc).nonempty
  obtain ⟨j, hj, hjb⟩ := hbad (M k) δ hδE
  obtain ⟨hdown, hnat⟩ := hf (M k) j hj
  refine hjb (mem_basic_of_notMem_downSet hdown
    (fun ⟨n, hn, h⟩ ↦ hnat ⟨n, Finset.mem_union_left _ hn, h⟩) (fun n h ↦ ?_) fun i h ↦ ?_)
  · by_contra hnδ
    exact hkexc ⟨n, mem_biUnion hj ⟨hd j hj k hkK' h, hnδ⟩, hmem.2 ⟨j, hj, h⟩⟩
  · exact ((hρ i (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, h⟩⟩)).trans
      (hβ ρ (mem_insert _ _))).le.trans hβδ

/-- **The key lemma.** Let `E` be a cofinal set of indices, `γ` an index and `F`, `T` finite sets
of natural numbers. There is a compact set `K` such that every `x : ℕ → FranklinRajagopalan` whose
coordinates in `T` avoid `K` has, for some `δ ∈ E`, all its coordinates in `T` in
`basic γ δ F`. -/
theorem exists_isCompact_forall_exists_mem_basic {E : Set Index} (hE : IsCofinal E) (γ : Index)
    (F T : Finset ℕ) :
    ∃ K : Set FranklinRajagopalan, IsCompact K ∧ ∀ x : ℕ → FranklinRajagopalan,
      (∀ j ∈ T, x j ∉ K) → ∃ δ ∈ E, ∀ j ∈ T, x j ∈ basic γ δ F := by
  obtain ⟨M, hM⟩ := exists_finset_forall_exists_mem_basic hE γ F T
  exact ⟨downSet γ ∪ nat '' ↑(F ∪ M),
    (isCompact_downSet γ).union ((Finset.finite_toSet _).image nat).isCompact,
    fun x hx ↦ hM x fun j hj ↦ not_or.1 (hx j hj)⟩

/-! ### Closures in the power of the one-point compactification -/

/-- The point of the countable power obtained from `p : ℕ → OnePoint FranklinRajagopalan` by
replacing each coordinate `∞` with `x`. -/
def fill (p : ℕ → OnePoint FranklinRajagopalan) (x : FranklinRajagopalan) (j : ℕ) :
    FranklinRajagopalan :=
  (p j).elim x id

/-- `fill p x` is `x` at the coordinates where `p` is `∞`. -/
theorem fill_of_eq_infty {p : ℕ → OnePoint FranklinRajagopalan} {x : FranklinRajagopalan}
    {j : ℕ} (h : p j = ∞) : fill p x j = x := by
  simp [fill, h]

/-- `fill p x` agrees with `p` at the other coordinates. -/
theorem fill_of_eq_coe {p : ℕ → OnePoint FranklinRajagopalan} {x y : FranklinRajagopalan}
    {j : ℕ} (h : p j = y) : fill p x j = y := by
  simp [fill, h]

/-- A bound for the index coordinates of a point of the power of the one-point compactification. -/
theorem exists_forall_eq_index_lt (p : ℕ → OnePoint FranklinRajagopalan) :
    ∃ ρ : Index, ∀ j β, p j = ↑(index β) → β < ρ := by
  obtain ⟨ρ, hρ⟩ := exists_forall_lt_of_countable_towerLength
    (s := ⋃ j, {β | p j = ↑(index β)})
    (countable_iUnion fun j ↦ Set.Subsingleton.countable fun a ha b hb ↦
      index_injective (OnePoint.coe_injective (ha.symm.trans hb)))
  exact ⟨ρ, fun j β h ↦ hρ β (mem_iUnion.2 ⟨j, h⟩)⟩

/-- Above a bound `ρ` for the index coordinates of `p`, the lower bound of an admissible
parameter at a coordinate of `fill p (index δ)` is below `δ`. -/
theorem fst_lt_of_nbhdPred_fill {p : ℕ → OnePoint FranklinRajagopalan} {ρ δ : Index}
    (hρ : ∀ j β, p j = ↑(index β) → β < ρ) (hρδ : ρ < δ) {j : ℕ}
    {q : WithBot Index × Finset ℕ} (hq : nbhdPred (fill p (index δ) j) q) : q.1 < δ := by
  cases hpj : p j with
  | infty =>
    rw [fill_of_eq_infty hpj] at hq
    exact hq
  | coe y =>
    rw [fill_of_eq_coe hpj] at hq
    cases y with
    | nat n =>
      rw [nbhdPred_nat] at hq
      rw [hq]
      exact WithBot.bot_lt_coe δ
    | index β => exact hq.trans (WithBot.coe_lt_coe.2 ((hρ j β hpj).trans hρδ))

/-- A neighbourhood of a point `y` of the countable power contains the basic neighbourhood given by
a length `N` and admissible parameters `c j`: the points whose coordinates `j < N` lie in
`nbhdSet (y j) (c j)`. -/
theorem exists_nbhdSet_subset_of_mem_nhds {y : ℕ → FranklinRajagopalan}
    {U : Set (ℕ → FranklinRajagopalan)} (hU : U ∈ 𝓝 y) :
    ∃ N : ℕ, ∃ c : ℕ → WithBot Index × Finset ℕ, (∀ j, nbhdPred (y j) (c j)) ∧
      {x | ∀ j < N, x j ∈ nbhdSet (y j) (c j)} ⊆ U := by
  classical
  rw [nhds_pi] at hU
  obtain ⟨⟨T, c⟩, ⟨hT, hc⟩, hTc⟩ :=
    (hasBasis_pi fun j ↦ hasBasis_nhds_nbhdSet (y j)).mem_iff.1 hU
  obtain ⟨N, hN⟩ := hT.bddAbove
  refine ⟨N + 1, fun j ↦ if j ∈ T then c j else (⊥, ∅), fun j ↦ ?_,
    fun x hx ↦ hTc fun j hj ↦ ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hc j h, nbhdPred_bot_empty _]
  · simpa [hj] using hx j (Nat.lt_succ_of_le (hN hj))

/-- **Pressing down on shapes.** Let `N δ` and `c δ` describe a basic neighbourhood for each index
`δ`, and suppose that for `δ` in a stationary set `S` above an index `ρ` every lower bound
`(c δ j).1` is below `δ`. Then one shape `N₀`, `c₀` is taken on a stationary subset `E` of `S`. -/
theorem exists_isStationary_subset_forall_eq {S : Set Index} (hS : IsStationary S) (ρ : Index)
    (N : Index → ℕ) (c : Index → ℕ → WithBot Index × Finset ℕ)
    (hc : ∀ δ ∈ S, ρ < δ → ∀ j, (c δ j).1 < δ) :
    ∃ N₀ : ℕ, ∃ c₀ : ℕ → WithBot Index × Finset ℕ, ∃ E ⊆ S, IsStationary E ∧
      (∀ δ ∈ E, N δ = N₀) ∧ ∀ δ ∈ E, ∀ j < N₀, c δ j = c₀ j := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_isStationary_inter_preimage_singleton_of_countable (isStationary_inter_Ioi hS ρ) N
  obtain ⟨c₀, E, hES, hE, hEc⟩ := exists_isStationary_forall_lt_eq hN₀ c N₀
    fun δ hδ j _ ↦ hc δ hδ.1.1 hδ.1.2 j
  exact ⟨N₀, c₀, E, fun δ hδ ↦ (hES hδ).1.1, hE, fun δ hδ ↦ (hES hδ).2, hEc⟩

/-- Finitely many basic sets shrink uniformly: for parameters `c₀ j`, `j < N`, there are one index
`γ` and one finite set `F` with `basic γ δ F ⊆ basic (c₀ j).1 δ (c₀ j).2` for every `j < N` and
every index `δ`. -/
theorem exists_forall_lt_basic_subset_basic (c₀ : ℕ → WithBot Index × Finset ℕ) (N : ℕ) :
    ∃ γ : Index, ∃ F : Finset ℕ, ∀ j < N, ∀ δ, basic γ δ F ⊆ basic (c₀ j).1 δ (c₀ j).2 := by
  obtain ⟨γ, hγ⟩ := exists_forall_lt_of_countable_towerLength
    (s := ⋃ j ∈ Iio N, {g : Index | (c₀ j).1 = g})
    ((finite_Iio N).countable.biUnion fun j _ ↦ Set.Subsingleton.countable fun a ha b hb ↦
      WithBot.coe_injective (ha.symm.trans hb))
  have hgγ (j : ℕ) (hj : j < N) : (c₀ j).1 ≤ γ := by
    cases h : (c₀ j).1 with
    | bot => exact bot_le
    | coe g => exact WithBot.coe_le_coe.2 (hγ g (mem_biUnion hj h)).le
  have hFfin : (⋃ j ∈ Iio N, (↑(c₀ j).2 ∪ (lowCotower (c₀ j).1 \ cotower γ))).Finite :=
    (finite_Iio N).biUnion fun j hj ↦ (Finset.finite_toSet _).union (by
      have := lowCotower_almostSubset (hgγ j hj)
      rwa [almostSubset_iff, lowCotower_coe] at this)
  have hF (j : ℕ) (hj : j < N) :
      ↑(c₀ j).2 ∪ (lowCotower (c₀ j).1 \ cotower γ) ⊆ (hFfin.toFinset : Set ℕ) := fun n hn ↦ by
    rw [Set.Finite.coe_toFinset]
    exact mem_biUnion hj hn
  exact ⟨γ, hFfin.toFinset, fun j hj δ ↦ basic_subset_basic (hgγ j hj)
    (fun n hn ↦ hF j hj (Or.inl hn)) (fun n hn ↦ hF j hj (Or.inr hn)) δ⟩

/-- **The main lemma.** Let `A` be a closed set of the countable power and
`p : ℕ → OnePoint FranklinRajagopalan`. If, for stationary many indices `δ`, the point
`fill p (index δ)` (each coordinate `∞` of `p` replaced by `δ`) lies outside `A`, then `p` is not
in the closure of `A` in the power of the one-point compactification.

For each such `δ` a basic neighbourhood of `fill p (index δ)` misses `A`. Above a bound `ρ` for
the index coordinates of `p` its lower bounds are regressive, so pressing down, it may be taken of
the same shape for stationary many `δ`, with one lower bound `γ` and one finite set `F`; the key
lemma, at the coordinates where `p` is `∞`, then gives a neighbourhood of `p` missing `A`. -/
theorem notMem_closure_image_of_isStationary {A : Set (ℕ → FranklinRajagopalan)}
    (hA : IsClosed A) (p : ℕ → OnePoint FranklinRajagopalan) {S : Set Index}
    (hS : IsStationary S) (hSA : ∀ δ ∈ S, fill p (index δ) ∉ A) :
    p ∉ closure ((fun x j ↦ (x j : OnePoint FranklinRajagopalan)) '' A) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_forall_eq_index_lt p
  -- for `δ ∈ S`, a basic neighbourhood of `fill p (index δ)` missing `A`
  have hnb (δ : Index) : ∃ N : ℕ, ∃ c : ℕ → WithBot Index × Finset ℕ,
      (∀ j, nbhdPred (fill p (index δ) j) (c j)) ∧
      (δ ∈ S → {x | ∀ j < N, x j ∈ nbhdSet (fill p (index δ) j) (c j)} ⊆ Aᶜ) := by
    by_cases hδ : δ ∈ S
    · obtain ⟨N, c, hc, hcA⟩ :=
        exists_nbhdSet_subset_of_mem_nhds (hA.isOpen_compl.mem_nhds (hSA δ hδ))
      exact ⟨N, c, hc, fun _ ↦ hcA⟩
    · exact ⟨0, fun _ ↦ (⊥, ∅), fun _ ↦ nbhdPred_bot_empty _, fun h ↦ absurd h hδ⟩
  choose N c hc hcA using hnb
  -- pressing down: one shape `N₀`, `c₀` on a stationary set `E ⊆ S`
  obtain ⟨N₀, c₀, E, hES, hE, hEN, hEc⟩ := exists_isStationary_subset_forall_eq hS ρ N c
    fun δ _ hρδ j ↦ fst_lt_of_nbhdPred_fill hρ hρδ (hc δ j)
  obtain ⟨δ₀, hδ₀⟩ := hE.nonempty
  -- one lower bound `γ` and one finite set `F` for the coordinates `j < N₀`
  obtain ⟨γ, F, hbasic⟩ := exists_forall_lt_basic_subset_basic c₀ N₀
  -- the key lemma, at the coordinates `j < N₀` where `p` is `∞`
  obtain ⟨K, hK, hKx⟩ := exists_isCompact_forall_exists_mem_basic hE.isCofinal γ F
    ((Finset.range N₀).filter fun j ↦ p j = ∞)
  -- a neighbourhood of `p` missing `A`
  let O : ℕ → Set (OnePoint FranklinRajagopalan) := fun j ↦
    (p j).elim ((↑) '' K)ᶜ fun y ↦ (↑) '' nbhdSet y (c₀ j)
  have hOo (j : ℕ) : IsOpen (O j) := by
    cases hpj : p j with
    | infty =>
      simp only [O, hpj, OnePoint.elim_infty]
      exact OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩
    | coe y =>
      simp only [O, hpj, OnePoint.elim_some]
      exact OnePoint.isOpen_image_coe.2 (isOpen_nbhdSet _ _)
  have hpW : p ∈ (Iio N₀).pi O := fun j hj ↦ by
    cases hpj : p j with
    | infty =>
      simp only [O, hpj, OnePoint.elim_infty]
      exact OnePoint.infty_notMem_image_coe
    | coe y =>
      simp only [O, hpj, OnePoint.elim_some]
      refine mem_image_of_mem _ (mem_nbhdSet_self ?_)
      have h := hc δ₀ j
      rwa [fill_of_eq_coe hpj, hEc δ₀ hδ₀ j hj] at h
  intro hp
  obtain ⟨_, hzW, a, haA, rfl⟩ :=
    mem_closure_iff.1 hp _ (isOpen_set_pi (finite_Iio N₀) fun j _ ↦ hOo j) hpW
  obtain ⟨δ, hδE, hδ⟩ := hKx a fun j hj ↦ by
    obtain ⟨hjN, hpj⟩ := Finset.mem_filter.1 hj
    have := hzW j (Finset.mem_range.1 hjN)
    simp only [O, hpj, OnePoint.elim_infty] at this
    exact fun haK ↦ this (mem_image_of_mem _ haK)
  refine hcA δ (hES hδE) (fun j hj ↦ ?_) haA
  rw [hEN δ hδE] at hj
  rw [hEc δ hδE j hj]
  have hzj := hzW j hj
  cases hpj : p j with
  | infty =>
    rw [fill_of_eq_infty hpj, nbhdSet_index]
    exact hbasic j hj δ (hδ j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hpj⟩))
  | coe y =>
    rw [fill_of_eq_coe hpj]
    simp only [O, hpj, OnePoint.elim_some] at hzj
    exact OnePoint.coe_injective.mem_set_image.1 hzj

end TopologyByExample.FranklinRajagopalan

namespace TopologyByExample.FranklinRajagopalanPower

open FranklinRajagopalan

/-- **The countable power of the Franklin–Rajagopalan space is normal.** Two disjoint closed sets
`A` and `B` have disjoint closures in the compact Hausdorff power of the one-point
compactification: at a point `p` of both, for each index `δ` the point `fill p (index δ)` misses
`A` or misses `B`, so it misses one of them for stationary many `δ`, and then `p` is not in the
closure of that one. Disjoint neighbourhoods of the closures there restrict to disjoint
neighbourhoods of `A` and `B`. -/
instance instNormalSpace : NormalSpace (ℕ → FranklinRajagopalan) :=
  Continuous.normalSpace_of_disjoint_closure_image
    (f := fun x j ↦ (x j : OnePoint FranklinRajagopalan))
    (continuous_pi fun j ↦ OnePoint.continuous_coe.comp (continuous_apply j))
    fun A B hA hB hAB ↦ Set.disjoint_left.2 fun p hpA hpB ↦ by
      have huniv : IsStationary (univ : Set Index) := IsStationary.univ
      have hU : (univ : Set Index) =
          {δ | fill p (index δ) ∉ A} ∪ {δ | fill p (index δ) ∉ B} := by
        ext δ
        simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
        by_contra h
        push Not at h
        exact Set.disjoint_left.1 hAB h.1 h.2
      rw [hU, isStationary_union_iff aleph0_lt_cof_index.ne'] at huniv
      rcases huniv with h | h
      · exact notMem_closure_image_of_isStationary hA p h (fun δ hδ ↦ hδ) hpA
      · exact notMem_closure_image_of_isStationary hB p h (fun δ hδ ↦ hδ) hpB

/-- **The sum of the countable power of the Franklin–Rajagopalan space with the one-point
compactification of the rational sequence topology is normal.** -/
theorem normalSpace_sum_onePoint :
    NormalSpace ((ℕ → FranklinRajagopalan) ⊕ OnePoint RationalSequence) :=
  inferInstance

end TopologyByExample.FranklinRajagopalanPower
