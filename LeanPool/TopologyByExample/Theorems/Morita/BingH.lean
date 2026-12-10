/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.GDelta
public import LeanPool.TopologyByExample.Theorems.Morita.PerfectlyNormalProd

/-!
# Bing's Example H over an arbitrary label set

For a type `P` of labels, `BingH P` is Bing's Example H built over `P`: its points are the
functions `y : Set P → ℕ`. Each label `p` gives the distinguished point `point p`, whose value at
`q` is `1` if `p ∈ q` and `0` otherwise. Every other point is isolated. A neighbourhood base at
`point p` consists of the sets `spike (point p) r n`: the point itself together with all functions
taking values larger than `n + 1` everywhere and having the same parity as `point p` at each
coordinate of the finite set `r`.

We prove that `BingH P` is `T₁`, completely normal and perfectly normal, so by Morita's theorem
its product with every metrizable space is normal. We also record the intersection property used
in K. Chiba's product arguments: if two distinguished points agree on the coordinates common to
two finite sets `r` and `r'`, their spikes over `r` and `r'` meet in a non-distinguished point.

The library's `TopologyByExample.BingExampleH` (in `TopologyByExample.Spaces.BingPart01`, written
by Codex (OpenAI's AI model) and Gemini (Google's AI model) under the direction of David R.
MacIver) is the special case `P = ℝ`; its definitions and the proofs of the separation properties
are adapted here to a general label set.

## Main definitions

* `TopologyByExample.Morita.BingH`: Bing's Example H over a label set.
* `TopologyByExample.Morita.BingH.point`, `TopologyByExample.Morita.BingH.spike`.

## Main results

* `TopologyByExample.Morita.BingH.nhds_point`: the spike neighbourhood base.
* Instances `T1Space`, `CompletelyNormalSpace`, `PerfectlyNormalSpace`.
* `TopologyByExample.Morita.BingH.tail_inter_tail_nonempty`: the intersection property.
* `TopologyByExample.Morita.BingH.normalSpace_prod_metrizable`: `BingH P` is a test space.

## References

* R. H. Bing, *Metrization of topological spaces*, Canad. J. Math. 3 (1951), Example H.
* K. Chiba's work on products with Bing-type spaces (her 1985 thesis), read for the
  intersection property and its use in product arguments.

This file is infrastructure for the proof of Morita's conjecture M(b) (catalogue problem
TBE-OP-0042) in `TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita

/-- Bing's Example H over the label set `P`: the functions from subsets of `P` to `ℕ`, with the
topology described in the module docstring. -/
@[ext] structure BingH (P : Type) where
  /-- The value at each subset of the label set. -/
  value : Set P → ℕ

namespace BingH

variable {P : Type}

/-- The distinguished point of a label `p`: the indicator of membership of `p`. -/
def point (p : P) : BingH P := by
  classical
  exact ⟨fun q ↦ if p ∈ q then 1 else 0⟩

/-- A distinguished point vanishes at the empty coordinate. -/
theorem point_empty (p : P) : (point p).value ∅ = 0 := by simp [point]

/-- The value of a distinguished point at a coordinate is at most one. -/
theorem point_value_le_one (p : P) (q : Set P) : (point p).value q ≤ 1 := by
  classical
  simp only [point]
  split_ifs <;> omega

/-- The parity of a distinguished point at `q` records whether its label lies in `q`. -/
theorem point_value_mod_two (p : P) (q : Set P) :
    (point p).value q % 2 = (point p).value q :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (point_value_le_one p q))

/-- Distinct labels give distinct distinguished points. -/
theorem point_injective : Function.Injective (point : P → BingH P) := by
  classical
  intro r s h
  have he := congrArg (fun x : BingH P ↦ x.value {r}) h
  by_contra hrs
  simp [point, Ne.symm hrs] at he

/-- Uniformly high functions with a prescribed parity pattern on a finite set of coordinates. -/
def tail (x : BingH P) (r : Finset (Set P)) (n : ℕ) : Set (BingH P) :=
  {y | (∀ q, n + 1 < y.value q) ∧ ∀ q ∈ r, y.value q % 2 = x.value q % 2}

/-- The centre together with its high finite-parity tail. -/
def spike (x : BingH P) (r : Finset (Set P)) (n : ℕ) : Set (BingH P) := {x} ∪ tail x r n

/-- A tail contains no distinguished point. -/
theorem not_point_mem_tail (x : BingH P) (r : Finset (Set P)) (n : ℕ) (p : P) :
    point p ∉ tail x r n := by
  intro h
  have := h.1 ∅
  rw [point_empty] at this
  omega

/-- Only the centre of a spike can be distinguished. -/
theorem point_mem_spike_iff (x : BingH P) (r : Finset (Set P)) (n : ℕ) (p : P) :
    point p ∈ spike x r n ↔ point p = x := by
  simp only [spike, mem_union, mem_singleton_iff, not_point_mem_tail, or_false]

/-- Basic neighbourhoods: spikes at distinguished points, singletons elsewhere. -/
def basic (x : BingH P) (a : Finset (Set P) × ℕ) : Set (BingH P) := by
  classical
  exact if x ∈ range point then spike x a.1 a.2 else {x}

/-- A distinguished point has the spike neighbourhoods. -/
theorem basic_point (p : P) (a : Finset (Set P) × ℕ) :
    basic (point p) a = spike (point p) a.1 a.2 := by simp [basic]

/-- An ordinary point has singleton basic neighbourhoods. -/
theorem basic_other {x : BingH P} (hx : x ∉ range point) (a : Finset (Set P) × ℕ) :
    basic x a = {x} := by simp [basic, hx]

/-- Each basic neighbourhood contains its centre. -/
theorem mem_basic_self (x : BingH P) (a : Finset (Set P) × ℕ) : x ∈ basic x a := by
  classical
  by_cases hx : x ∈ range point <;> simp [basic, hx, spike]

/-- Enlarging the coordinate set and the height shrinks a basic neighbourhood. -/
theorem basic_anti (x : BingH P) {a b : Finset (Set P) × ℕ}
    (hr : a.1 ⊆ b.1) (hn : a.2 ≤ b.2) : basic x b ⊆ basic x a := by
  classical
  by_cases hx : x ∈ range point
  · simp only [basic, hx, ↓reduceIte, spike]
    apply union_subset_union_right
    exact fun y hy ↦ ⟨fun q ↦ lt_of_le_of_lt (Nat.add_le_add_right hn 1) (hy.1 q),
      fun q hq ↦ hy.2 q (hr hq)⟩
  · simp only [basic, hx, ↓reduceIte, subset_refl]

/-- A basic set centred at one of its points lies inside it. -/
theorem basic_trans {x y : BingH P} {a : Finset (Set P) × ℕ}
    (hy : y ∈ basic x a) : basic y a ⊆ basic x a := by
  classical
  by_cases hx : x ∈ range point
  · have hb : basic x a = spike x a.1 a.2 := by simp only [basic, ite_eq_left hx]
    rw [hb] at hy ⊢
    by_cases hyp : y ∈ range point
    · obtain ⟨p, rfl⟩ := hyp
      have he := (point_mem_spike_iff x a.1 a.2 p).1 hy
      rw [he, hb]
    · rw [basic_other hyp]
      exact singleton_subset_iff.2 hy
  · rw [basic_other hx] at hy ⊢
    obtain rfl : y = x := hy
    rw [basic_other hx]

/-- The prescribed neighbourhood filter. -/
def neighbourhoods (x : BingH P) : Filter (BingH P) :=
  ⨅ a : Finset (Set P) × ℕ, 𝓟 (basic x a)

/-- The basic sets form a directed family. -/
theorem basis_filter (x : BingH P) :
    (neighbourhoods x).HasBasis (fun _ ↦ True) (basic x) := by
  classical
  apply hasBasis_iInf_principal
  intro a b
  exact ⟨(a.1 ∪ b.1, max a.2 b.2),
    basic_anti x Finset.subset_union_left (le_max_left _ _),
    basic_anti x Finset.subset_union_right (le_max_right _ _)⟩

/-- The topology of Bing's Example H. -/
instance : TopologicalSpace (BingH P) := .mkOfNhds neighbourhoods

/-- The basic sets form a neighbourhood base at every point. -/
theorem nhds_basis (x : BingH P) : (𝓝 x).HasBasis (fun _ ↦ True) (basic x) := by
  have he : 𝓝 x = neighbourhoods x := nhds_mkOfNhds_of_hasBasis basis_filter
    (fun x a _ ↦ mem_basic_self x a) (fun x a _ ↦ (basis_filter x).eventually_iff.2
      ⟨a, trivial, fun y hy ↦ (basis_filter y).mem_iff.2 ⟨a, trivial, basic_trans hy⟩⟩) x
  exact he ▸ basis_filter x

/-- Distinguished points have the spike neighbourhood base. -/
theorem nhds_point (p : P) : (𝓝 (point p)).HasBasis (fun _ ↦ True)
    (fun a : Finset (Set P) × ℕ ↦ spike (point p) a.1 a.2) := by
  rw [← show basic (point p) = (fun a ↦ spike (point p) a.1 a.2) from funext (basic_point p)]
  exact nhds_basis (point p)

/-- All basic neighbourhoods are open. -/
theorem isOpen_basic (x : BingH P) (a : Finset (Set P) × ℕ) : IsOpen (basic x a) := by
  apply isOpen_iff_mem_nhds.2
  exact fun y hy ↦ (nhds_basis y).mem_iff.2 ⟨a, trivial, basic_trans hy⟩

/-- Every spike at a distinguished point is open. -/
theorem isOpen_spike (p : P) (r : Finset (Set P)) (n : ℕ) : IsOpen (spike (point p) r n) :=
  basic_point p (r, n) ▸ isOpen_basic (point p) (r, n)

/-- Every non-distinguished point is isolated. -/
theorem isOpen_singleton_of_not_principal {x : BingH P} (hx : x ∉ range point) :
    IsOpen ({x} : Set (BingH P)) :=
  basic_other hx (∅, 0) ▸ isOpen_basic x (∅, 0)

/-- Any set of non-distinguished points is open. -/
theorem isOpen_of_disjoint_principals {s : Set (BingH P)} (hs : Disjoint s (range point)) :
    IsOpen s := by
  apply isOpen_iff_forall_mem_open.2
  intro x hx
  exact ⟨{x}, singleton_subset_iff.2 hx,
    isOpen_singleton_of_not_principal (disjoint_left.1 hs hx), rfl⟩

/-- The set of distinguished points is closed. -/
theorem isClosed_principals : IsClosed (range (point : P → BingH P)) :=
  isOpen_compl_iff.1 (isOpen_of_disjoint_principals disjoint_compl_left)

/-- A basic neighbourhood preserves every prescribed parity coordinate. -/
theorem basic_parity (x : BingH P) (a : Finset (Set P) × ℕ) {y : BingH P}
    (hy : y ∈ basic x a) {q : Set P} (hq : q ∈ a.1) : y.value q % 2 = x.value q % 2 := by
  classical
  by_cases hx : x ∈ range point
  · rw [basic, ite_eq_left hx] at hy
    rcases hy with he | hy
    · exact congrArg (fun z : BingH P ↦ z.value q % 2) he
    · exact hy.2 q hq
  · rw [basic_other hx] at hy
    exact congrArg (fun z : BingH P ↦ z.value q % 2) hy

/-- Every set of points with a fixed parity at a coordinate is clopen. -/
theorem isClopen_parity (q : Set P) (k : ℕ) :
    IsClopen {x : BingH P | x.value q % 2 = k} := by
  classical
  constructor
  · apply isOpen_compl_iff.1
    apply isOpen_iff_mem_nhds.2
    intro x hx
    refine (nhds_basis x).mem_iff.2 ⟨({q}, 0), trivial, ?_⟩
    intro y hy he
    exact hx ((basic_parity x ({q}, 0) hy (Finset.mem_singleton_self q)).symm.trans he)
  · apply isOpen_iff_mem_nhds.2
    intro x hx
    refine (nhds_basis x).mem_iff.2 ⟨({q}, 0), trivial, ?_⟩
    intro y hy
    exact (basic_parity x ({q}, 0) hy (Finset.mem_singleton_self q)).trans hx

/-- The clopen set of points with odd value at the coordinate `q`. -/
def yes (q : Set P) : Set (BingH P) := {x | x.value q % 2 = 1}

/-- The odd-parity set at a coordinate is clopen. -/
theorem isClopen_yes (q : Set P) : IsClopen (yes q) := isClopen_parity q 1

/-- A distinguished point has odd value at `q` exactly when its label lies in `q`. -/
@[simp]
theorem point_mem_yes (r : P) (q : Set P) : point r ∈ yes q ↔ r ∈ q := by
  classical
  by_cases h : r ∈ q <;> simp [yes, point, h]

/-- Bing's Example H is completely normal: the parity at the coordinate given by the labels of a
set separates it from any set separated from it. -/
instance : CompletelyNormalSpace (BingH P) := by
  refine ⟨fun {s t} hst hts ↦ SeparatedNhds.disjoint_nhdsSet ?_⟩
  let H := yes (point ⁻¹' s)
  have hH : IsClopen H := isClopen_yes _
  have hd : Disjoint s t := hst.mono_left subset_closure
  refine ⟨(H \ closure t) ∪ (s \ range point), (Hᶜ \ closure s) ∪ (t \ range point),
    (hH.isOpen.sdiff isClosed_closure).union (isOpen_of_disjoint_principals disjoint_sdiff_left),
    (hH.isClosed.isOpen_compl.sdiff isClosed_closure).union
      (isOpen_of_disjoint_principals disjoint_sdiff_left), ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨(point_mem_yes _ _).2 hx, disjoint_left.1 hts hx⟩
    · exact Or.inr ⟨hx, h⟩
  · intro x hx
    by_cases h : x ∈ range point
    · obtain ⟨r, rfl⟩ := h
      exact Or.inl ⟨fun hh ↦ disjoint_left.1 hd ((point_mem_yes _ _).1 hh) hx,
        disjoint_left.1 hst.symm hx⟩
    · exact Or.inr ⟨hx, h⟩
  · apply disjoint_left.2
    intro x h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h₂.1 h₁.1
    · exact h₁.2 (subset_closure h₂.1)
    · exact h₂.2 (subset_closure h₁.1)
    · exact disjoint_left.1 hd h₁.1 h₂.1

/-- Bing's Example H is `T₁`. -/
instance : T1Space (BingH P) := by
  refine ⟨fun x ↦ ?_⟩
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro y hy
  by_cases hyp : y ∈ range point
  · obtain ⟨p, rfl⟩ := hyp
    refine (nhds_point p).mem_iff.2 ⟨(∅, x.value ∅), trivial, ?_⟩
    intro z hz hzx
    obtain rfl : z = x := hzx
    rcases hz with he | hh
    · exact hy he.symm
    · have := hh.1 ∅
      omega
  · refine (nhds_basis y).mem_iff.2 ⟨(∅, 0), trivial, ?_⟩
    rw [basic_other hyp]
    exact singleton_subset_iff.2 hy

/-- The distinguished points form a discrete subspace. -/
theorem isDiscrete_principals : IsDiscrete (range (point : P → BingH P)) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  rintro _ ⟨p, rfl⟩
  refine ⟨basic (point p) (∅, 0), isOpen_basic _ _, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, q, rfl⟩
    rw [basic_point] at hx
    exact (point_mem_spike_iff _ _ _ _).1 hx
  · rintro rfl
    exact ⟨mem_basic_self _ _, mem_range_self p⟩

/-- The non-distinguished points of bounded value at the empty coordinate. -/
def level (n : ℕ) : Set (BingH P) := {x | x ∉ range point ∧ x.value ∅ ≤ n}

/-- A level consists of isolated points. -/
theorem isDiscrete_level (n : ℕ) : IsDiscrete (level n : Set (BingH P)) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.2
  intro x hx
  exact ⟨{x}, isOpen_singleton_of_not_principal hx.1,
    inter_eq_left.2 (singleton_subset_iff.2 hx)⟩

/-- A level is closed. -/
theorem isClosed_level (n : ℕ) : IsClosed (level n : Set (BingH P)) := by
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro x hx
  by_cases hxp : x ∈ range point
  · obtain ⟨p, rfl⟩ := hxp
    refine (nhds_point p).mem_iff.2 ⟨(∅, n), trivial, ?_⟩
    intro y hy hyl
    rcases hy with he | hh
    · exact hyl.1 (he ▸ mem_range_self p)
    · have := hh.1 ∅
      have := hyl.2
      omega
  · refine (nhds_basis x).mem_iff.2 ⟨(∅, 0), trivial, ?_⟩
    rw [basic_other hxp]
    exact singleton_subset_iff.2 hx

/-- Every subset of Bing's Example H is a countable intersection of open sets. -/
theorem isGδ_set (s : Set (BingH P)) : IsGδ s := by
  let F (n : ℕ) := (sᶜ ∩ range point) ∪ (sᶜ ∩ level n)
  have hc (n : ℕ) : IsClosed (F n) :=
    (isClosed_of_subset_discrete_closed inter_subset_right isDiscrete_principals
      isClosed_principals).union
      (isClosed_of_subset_discrete_closed inter_subset_right
        (isDiscrete_level n) (isClosed_level n))
  have he : s = ⋂ n, (F n)ᶜ := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.2 fun _ h ↦ h.elim (fun h ↦ h.1 hx) (fun h ↦ h.1 hx)
    · intro hx
      by_contra hxs
      by_cases hxp : x ∈ range point
      · exact mem_iInter.1 hx 0 (Or.inl ⟨hxs, hxp⟩)
      · exact mem_iInter.1 hx (x.value ∅) (Or.inr ⟨hxs, hxp, le_rfl⟩)
  rw [he]
  exact IsGδ.iInter_of_isOpen fun n ↦ (hc n).isOpen_compl

/-- Bing's Example H is perfectly normal. -/
instance : PerfectlyNormalSpace (BingH P) where
  closed_gdelta := fun {_} _ ↦ isGδ_set _

/-- Bing's Example H is a test space for Morita's conjecture M(b): its product with every
metrizable space is normal. -/
theorem normalSpace_prod_metrizable (M : Type*) [TopologicalSpace M] [MetrizableSpace M] :
    NormalSpace (BingH P × M) :=
  normalSpace_prod_of_perfectlyNormal_of_metrizable (BingH P) M

/-- **Intersection property.** If the labels `p` and `p'` lie in the same sets among the
coordinates common to `r` and `r'`, then the tails of `point p` over `r` and of `point p'` over
`r'` meet. -/
theorem tail_inter_tail_nonempty {p p' : P} {r r' : Finset (Set P)} (n n' : ℕ)
    (h : ∀ q ∈ r, q ∈ r' → (p ∈ q ↔ p' ∈ q)) :
    (tail (point p) r n ∩ tail (point p') r' n').Nonempty := by
  classical
  have hagree : ∀ q ∈ r, q ∈ r' → (point p).value q = (point p').value q := by
    intro q hq hq'
    simp only [point, h q hq hq']
  let y : BingH P := ⟨fun q ↦ 2 * (n + n' + 2) +
    if q ∈ r then (point p).value q else (point p').value q⟩
  refine ⟨y, ⟨fun q ↦ by simp only [y]; omega, fun q hq ↦ ?_⟩,
    ⟨fun q ↦ by simp only [y]; omega, fun q hq ↦ ?_⟩⟩
  · simp only [y, hq, ↓reduceIte]
    omega
  · by_cases hq' : q ∈ r
    · simp only [y, hq', ↓reduceIte, hagree q hq' hq]
      omega
    · simp only [y, hq', ↓reduceIte]
      omega

end BingH

end TopologyByExample.Morita
