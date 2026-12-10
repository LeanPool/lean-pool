/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactDecreasing
public import Mathlib.Order.Filter.Bases.Finite

/-!
# Balogh's layered topology

A transformation of the subsets of an index set assigns to each point a filter on the
preceding level. A cut on a level extends downwards by iterating the transformation.
This is the topological part of Z. Balogh's construction in *A small Dowker space in ZFC*.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace

namespace TopologyByExample.Balogh

variable {ι : Type*} (d : Set ι → Set ι)

/-- A filter on the preceding layer. Each cut and each finite set of excluded indices
contribute a constraint. -/
def traceFilter (a : ι) : Filter ι :=
  cofinite ⊓ ⨅ s : Set ι, 𝓟 {b | b ∈ d s ↔ a ∈ s}

theorem eventually_cut (a : ι) (s : Set ι) :
    ∀ᶠ b in traceFilter d a, b ∈ d s ↔ a ∈ s :=
  (inf_le_right.trans (iInf_le _ s) : traceFilter d a ≤ _) (by simp)

theorem eventually_avoid (a b : ι) : ∀ᶠ c in traceFilter d a, c ≠ b :=
  (inf_le_left : traceFilter d a ≤ cofinite) (by simp)

/-- The topology has a discrete bottom layer and one copy of the index set at each height. -/
structure Layers (_d : Set ι → Set ι) where
  /-- Horizontal coordinate. -/
  index : ι
  /-- Height above the bottom layer. -/
  height : ℕ

instance [Nonempty ι] : Nonempty (Layers d) := Nonempty.map (fun a ↦ ⟨a, 0⟩) inferInstance

instance [Nonempty ι] : Nontrivial (Layers d) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact ⟨⟨⟨a, 0⟩, ⟨a, 1⟩, fun h ↦ Nat.zero_ne_one (congrArg Layers.height h)⟩⟩

instance : TopologicalSpace (Layers d) where
  IsOpen U := ∀ a n, (⟨a, n + 1⟩ : Layers d) ∈ U →
    ∀ᶠ b in traceFilter d a, (⟨b, n⟩ : Layers d) ∈ U
  isOpen_univ := by simp
  isOpen_inter U V hU hV a n hx := (hU a n hx.1).and (hV a n hx.2)
  isOpen_sUnion F hF a n hx := by
    obtain ⟨U, hUF, ha⟩ := hx
    exact (hF U hUF a n ha).mono fun _ hb ↦ mem_sUnion_of_mem hb hUF

/-- The open-set test at every positive height. -/
theorem isOpen_iff (U : Set (Layers d)) : IsOpen U ↔
    ∀ a n, (⟨a, n + 1⟩ : Layers d) ∈ U →
      ∀ᶠ b in traceFilter d a, (⟨b, n⟩ : Layers d) ∈ U := Iff.rfl

instance : T1Space (Layers d) where
  t1 x := by
    apply isOpen_compl_iff.mp
    apply (isOpen_iff d _).2
    intro a n _
    filter_upwards [eventually_avoid d a x.index] with b hb
    exact fun h ↦ hb (congrArg Layers.index (mem_singleton_iff.mp h))

/-- The part of a level indexed by a specified set. -/
def slice (n : ℕ) (s : Set ι) : Set (Layers d) := {x | x.height = n ∧ x.index ∈ s}

/-- The extension of a cut in level `n` to every lower level. -/
def cell (n : ℕ) (s : Set ι) : Set (Layers d) :=
  {x | x.height ≤ n ∧ x.index ∈ d^[n - x.height] s}

theorem isOpen_cell (n : ℕ) (s : Set ι) : IsOpen (cell d n s) := by
  apply (isOpen_iff d _).2
  intro a k ha
  obtain ⟨hk, has⟩ := ha
  change k + 1 ≤ n at hk
  change a ∈ d^[n - (k + 1)] s at has
  filter_upwards [eventually_cut d a (d^[n - (k + 1)] s)] with b hb
  refine ⟨Nat.le_of_succ_le hk, ?_⟩
  change b ∈ d^[n - k] s
  rw [show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
  exact hb.mpr has

/-- Every layer point can be isolated from any other point of at least its height. -/
instance : ScatteredSpace (Layers d) := by
  apply scatteredSpace_iff_exists_isolated.2
  intro S hS
  obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := wellFounded_lt.has_min _ (hS.image Layers.height)
  refine ⟨x, hx, cell d x.height {x.index}, (isOpen_cell d _ _).mem_nhds ?_, ?_⟩
  · simp [cell]
  rintro y ⟨⟨hy, hindex⟩, hyS⟩
  have hheight := le_antisymm hy (Nat.le_of_not_gt (hmin _ ⟨y, hyS, rfl⟩))
  have hi : y.index = x.index := by simpa [hheight] using hindex
  change y = x
  cases x
  cases y
  simp_all

/-- Below the cut, take the opposite colour. Above it remove the closure of its top slice. -/
def opposite (n : ℕ) (s : Set ι) : Set (Layers d) :=
  {x | if x.height ≤ n then x ∉ cell d n s else x ∉ closure (slice d n s)}

theorem isOpen_opposite (n : ℕ) (s : Set ι) : IsOpen (opposite d n s) := by
  apply (isOpen_iff d _).2
  intro a k ha
  by_cases hk : k + 1 ≤ n
  · have hna : a ∉ d^[n - (k + 1)] s := by
      simpa [opposite, cell, hk] using ha
    filter_upwards [eventually_cut d a (d^[n - (k + 1)] s)] with b hb
    have hle := Nat.le_of_succ_le hk
    simpa [opposite, cell, hle, show n - k = n - (k + 1) + 1 by omega,
      Function.iterate_succ_apply'] using (fun h ↦ hna (hb.mp h) : b ∉ d (d^[n - (k+1)] s))
  · have ha' : (⟨a, k + 1⟩ : Layers d) ∈ (closure (slice d n s))ᶜ := by
      simpa [opposite, hk] using ha
    have h := (isOpen_iff d _).1 isClosed_closure.isOpen_compl a k ha'
    filter_upwards [h] with b hb
    by_cases hk' : k ≤ n
    · obtain rfl : k = n := by omega
      have hbs : b ∉ s := fun hbs ↦ hb (subset_closure (show
        (⟨b, k⟩ : Layers d) ∈ slice d k s from ⟨rfl, hbs⟩))
      simpa [opposite, cell] using hbs
    · simpa [opposite, hk'] using hb

theorem disjoint_cell_opposite (n : ℕ) (s : Set ι) :
    Disjoint (cell d n s) (opposite d n s) := by
  refine Set.disjoint_left.2 fun x hx ho ↦ ?_
  exact (show x ∉ cell d n s by simpa [opposite, hx.1] using ho) hx

private def stripe (H K : Set (Layers d)) (n : ℕ) : Set (Layers d) :=
  cell d n {a | (⟨a, n⟩ : Layers d) ∈ H} ∩
    ⋂ k ∈ Finset.range (n+1), opposite d k {a | (⟨a, k⟩ : Layers d) ∈ K}

private theorem isOpen_stripe (H K : Set (Layers d)) (n : ℕ) : IsOpen (stripe d H K n) :=
  (isOpen_cell d _ _).inter (isOpen_biInter_finset fun k _ ↦ isOpen_opposite d k _)

private theorem mem_stripe {H K : Set (Layers d)} (hHK : Disjoint H (closure K))
    {x : Layers d} (hx : x ∈ H) : x ∈ stripe d H K x.height := by
  obtain ⟨a, n⟩ := x
  refine ⟨by simpa [cell] using hx, mem_iInter₂.2 fun k hk ↦ ?_⟩
  change k ∈ Finset.range (n+1) at hk
  have hkn := Finset.mem_range.mp hk
  rcases Nat.eq_or_lt_of_le (show k ≤ n by omega) with rfl | hlt
  · have := Set.disjoint_left.1 hHK hx
    simpa [opposite, cell] using (fun h ↦ this (subset_closure h) :
      (⟨a, k⟩ : Layers d) ∉ K)
  · have hsub : slice d k {b | (⟨b, k⟩ : Layers d) ∈ K} ⊆ K := by
      rintro ⟨b, j⟩ ⟨rfl, hm⟩
      exact hm
    have := Set.disjoint_left.1 hHK hx
    simpa [opposite, Nat.not_le.mpr hlt] using
      (fun h ↦ this (closure_mono hsub h) : (⟨a, n⟩ : Layers d) ∉ closure _)

private theorem disjoint_stripe_of_le (H K : Set (Layers d)) {m n : ℕ} (hle : m ≤ n) :
    Disjoint (stripe d H K n) (stripe d K H m) := by
  apply Set.disjoint_left.2
  intro x hx hy
  refine Set.disjoint_left.1 (disjoint_cell_opposite d m _) hy.1 ?_
  exact mem_iInter₂.1 hx.2 m (Finset.mem_range.mpr (by omega))

instance : CompletelyNormalSpace (Layers d) where
  completely_normal := by
    intro H K hKH hHK
    apply separatedNhds_iff_disjoint.1
    refine ⟨⋃ n, stripe d H K n, ⋃ n, stripe d K H n, isOpen_iUnion (isOpen_stripe d _ _),
      isOpen_iUnion (isOpen_stripe d _ _), fun x hx ↦ mem_iUnion.2 ⟨x.height, mem_stripe d hHK hx⟩,
      fun x hx ↦ mem_iUnion.2 ⟨x.height, mem_stripe d hKH.symm hx⟩, ?_⟩
    refine Set.disjoint_left.2 fun x hx hy ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    rcases le_total m n with h | h
    · exact Set.disjoint_left.1 (disjoint_stripe_of_le d H K h) hn hm
    · exact Set.disjoint_left.1 (disjoint_stripe_of_le d K H h) hm hn

/-- In a neighbourhood of a particular point, propagate its desired colour downwards
intersecting with the neighbourhood at each new height. -/
private def colour (U : Set (Layers d)) (a : ι) (n : ℕ) : ℕ → Set ι
  | 0 => {a}
  | k + 1 => d (colour U a n k) ∩ {b | (⟨b, n - (k+1)⟩ : Layers d) ∈ U}

private theorem mem_of_colour {U : Set (Layers d)} {a : ι} {n : ℕ}
    (ha : (⟨a, n⟩ : Layers d) ∈ U) {b : ι} (j : ℕ) (h : b ∈ colour d U a n j) :
    (⟨b, n-j⟩ : Layers d) ∈ U := by
  cases j with
  | zero =>
    have hb : b = a := h
    simpa [hb] using ha
  | succ k => exact h.2

instance : ZeroDimensionalSpace (Layers d) := by
  classical
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ IsClopen.isOpen h)
  rintro ⟨a, n⟩ U ha hU
  let V : Set (Layers d) := {x | x.height ≤ n ∧ x.index ∈ colour d U a n (n - x.height)}
  have hVU : V ⊆ U := by
    rintro ⟨b, k⟩ ⟨hk, hb⟩
    change k ≤ n at hk
    simpa [show n - (n-k) = k by omega] using mem_of_colour d ha (n-k) hb
  have hstep (b : ι) (k : ℕ) (hk : k+1 ≤ n) :
      ∀ᶠ c in traceFilter d b, ((⟨c, k⟩ : Layers d) ∈ V ↔ (⟨b, k+1⟩ : Layers d) ∈ V) := by
    let S := colour d U a n (n-(k+1))
    have h₁ : ∀ᶠ c in traceFilter d b, c ∈ d S ↔ b ∈ S := eventually_cut d b S
    by_cases hb : b ∈ S
    · have hbV : (⟨b, k+1⟩ : Layers d) ∈ V := ⟨hk, hb⟩
      filter_upwards [h₁, (isOpen_iff d _).1 hU b k (hVU hbV)] with c hc hcU
      exact iff_of_true ⟨by change k ≤ n; omega, by
        change c ∈ colour d U a n (n-k)
        rw [show n-k = n-(k+1)+1 by omega]
        exact ⟨hc.mpr hb, by simpa [show n-(n-(k+1)+1) = k by omega] using hcU⟩⟩ hbV
    · filter_upwards [h₁] with c hc
      apply iff_of_false _ fun h ↦ hb h.2
      intro hv
      have hp := hv.2
      change c ∈ colour d U a n (n-k) at hp
      rw [show n-k = n-(k+1)+1 by omega] at hp
      exact hb (hc.mp hp.1)
  have hstep' (b : ι) (k : ℕ) :
      ∀ᶠ c in traceFilter d b, ((⟨c, k⟩ : Layers d) ∈ V ↔ (⟨b, k+1⟩ : Layers d) ∈ V) := by
    by_cases hk : k+1 ≤ n
    · exact hstep b k hk
    · filter_upwards [eventually_avoid d b a] with c hca
      apply iff_of_false _ (fun h ↦ hk h.1)
      rintro ⟨hle, hm⟩
      change k ≤ n at hle
      obtain rfl : k = n := by omega
      simp [colour, hca] at hm
  refine ⟨V, ⟨isOpen_compl_iff.mp ((isOpen_iff d _).2 fun b k h ↦
    (hstep' b k).mono fun _ hh ↦ fun hy ↦ h (hh.mp hy)), (isOpen_iff d _).2 fun b k h ↦
    (hstep' b k).mono fun _ hh ↦ hh.mpr h⟩, ⟨le_rfl, by simp [colour]⟩, hVU⟩

/-- Extract both finite parts of a trace neighbourhood. -/
theorem traceFilter_constraints {a : ι} {U : Set ι} (hU : U ∈ traceFilter d a) :
    ∃ (g : Finset (Set ι)) (h : Finset ι), ∀ b, b ∉ h →
      (∀ c ∈ g, (b ∈ d c ↔ a ∈ c)) → b ∈ U := by
  classical
  obtain ⟨⟨h, g⟩, ⟨hh, hg⟩, hsub⟩ := (hasBasis_cofinite.inf
    (hasBasis_iInf_principal_finite fun c : Set ι ↦ {b | b ∈ d c ↔ a ∈ c})).mem_iff.mp hU
  exact ⟨hg.toFinset, hh.toFinset, fun b hb hc ↦
    hsub ⟨by simpa using hb, mem_iInter₂.2 fun c hcg ↦ hc c (by simpa using hcg)⟩⟩

/-- The diagonal property prevents all point-finite refinements of the cover by finite
initial unions of levels. -/
theorem not_countablyMetacompactSpace_of_diagonal
    (diagonal : ∀ (f : ι → ℕ) (g : ι → Finset (Set ι)) (h : ι → Finset ι),
      ∃ a b, a ≠ b ∧ f a = f b ∧ b ∉ h a ∧ ∀ c ∈ g a, (b ∈ d c ↔ a ∈ c)) :
    ¬CountablyMetacompactSpace (Layers d) := by
  classical
  intro hc
  let F : ℕ → Set (Layers d) := fun n ↦ {x | n ≤ x.height}
  have hclosed (n : ℕ) : IsClosed (F n) := by
    apply isOpen_compl_iff.mp ((isOpen_iff d _).2 ?_)
    intro a k hx
    have hk : ¬ n ≤ k+1 := hx
    exact Eventually.of_forall fun _ h ↦ hk (Nat.le_succ_of_le h)
  have hempty : ⋂ n, F n = ∅ := eq_empty_of_forall_notMem fun x hx ↦
    Nat.not_succ_le_self _ (mem_iInter.1 hx (x.height+1))
  obtain ⟨G, ho, hFG, hg⟩ := exists_open_supersets_of_countablyMetacompactSpace F hclosed
    (fun _ _ h _ h' ↦ h.trans h') hempty
  have hex (a : ι) : ∃ n, (⟨a, 0⟩ : Layers d) ∉ G n := by
    by_contra! h
    exact (eq_empty_iff_forall_notMem.mp hg) _ (mem_iInter.2 h)
  choose N hN using hex
  have hcross (a : ι) : ∃ k, (⟨a, k⟩ : Layers d) ∉ G (N a) ∧
      (⟨a, k+1⟩ : Layers d) ∈ G (N a) := by
    by_contra! hf
    have hall (k : ℕ) : (⟨a, k⟩ : Layers d) ∉ G (N a) := by
      induction k with
      | zero => exact hN a
      | succ k ih => exact hf k ih
    exact hall (N a) (hFG _ (show (⟨a, N a⟩ : Layers d) ∈ F (N a) from Nat.le_refl _))
  choose k hk₀ hk₁ using hcross
  choose g h hgh using fun a ↦ traceFilter_constraints d ((isOpen_iff d _).1
    (ho (N a)) a (k a) (hk₁ a))
  obtain ⟨a, b, -, hab, havoid, hcut⟩ := diagonal (fun i ↦ Nat.pair (N i) (k i)) g h
  obtain ⟨hN', hk'⟩ := Nat.pair_eq_pair.mp hab
  exact hk₀ b (by simpa [← hk', ← hN'] using hgh a b havoid hcut)

end TopologyByExample.Balogh
