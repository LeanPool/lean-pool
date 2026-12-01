/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.Flow
public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Lifting a residue flow

This file proves a support-preserving extension of Krachun's Proposition 8 (*lifting a residue
flow*) to finite multigraphs that may have loops. An antisymmetric labelling `g` of the darts
by elements of an abelian group `A` whose divergence at every vertex lies in a subgroup `A'`
is congruent modulo `A'` to an `A`-valued flow supported on the same prescribed set of edges.

The proof is the elementary one indicated in the remark following the proposition, organised as
an induction on the number of non-loop edges: contracting a non-loop edge `e₀` merges its two
endpoints, the induction hypothesis gives a flow on the contracted graph, and the value on `e₀`
is then corrected so that the divergence vanishes at both endpoints of `e₀`.

The statement keeps track of a set `S` of edges supporting `g`, so that it applies to subgraphs.
-/

@[expose] public section

namespace SteinEquidissection

variable {V E A : Type*}

theorem mem_dartsAt [Fintype E] [DecidableEq V] (src dst : E → V) (v : V) (d : E × Bool) :
    d ∈ dartsAt src dst v ↔ dartSrc src dst d = v := by
  simp [dartsAt]

theorem dartSrc_false (src dst : E → V) (e : E) : dartSrc src dst (e, false) = src e := by
  simp [dartSrc]

theorem dartSrc_true (src dst : E → V) (e : E) : dartSrc src dst (e, true) = dst e := by
  simp [dartSrc]

/-- The sum of a function over the darts at `v`, written as a sum over edges. -/
theorem sum_dartsAt [Fintype E] [DecidableEq V] [AddCommGroup A] (src dst : E → V) (v : V)
    (h : E × Bool → A) :
    ∑ d ∈ dartsAt src dst v, h d =
      ∑ e, ((if src e = v then h (e, false) else 0) + (if dst e = v then h (e, true) else 0)) := by
  unfold dartsAt
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp [dartSrc, add_comm]

/-- The sum of a function over all darts, grouped by source vertex. -/
theorem sum_sum_dartsAt [Fintype E] [DecidableEq V] [AddCommGroup A] [Fintype V] (src dst : E → V)
    (h : E × Bool → A) :
    ∑ v, ∑ d ∈ dartsAt src dst v, h d = ∑ d, h d := by
  simp only [dartsAt]
  exact Finset.sum_fiberwise_of_maps_to (fun d _ => Finset.mem_univ (dartSrc src dst d)) h

/-- The sum of a function over all darts, grouped by edge. -/
theorem sum_darts [Fintype E] [AddCommGroup A] (h : E × Bool → A) :
    ∑ d, h d = ∑ e, (h (e, false) + h (e, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_comm]

theorem dartSrc_comp {V' : Type*} (φ : V → V') (src dst : E → V) (d : E × Bool) :
    dartSrc (φ ∘ src) (φ ∘ dst) d = φ (dartSrc src dst d) := by
  unfold dartSrc
  split_ifs <;> rfl

/-- Divergence after identifying vertices along a map `φ`. -/
theorem sum_dartsAt_comp [Fintype E] [DecidableEq V] [AddCommGroup A] [Fintype V] (φ : V → V)
    (src dst : E → V) (v : V) (h : E × Bool → A) :
    ∑ d ∈ dartsAt (φ ∘ src) (φ ∘ dst) v, h d =
      ∑ v' with φ v' = v, ∑ d ∈ dartsAt src dst v', h d := by
  have key : ∀ v' ∈ Finset.univ.filter (fun v' => φ v' = v),
      ∑ d ∈ dartsAt src dst v', h d =
        ∑ d ∈ (dartsAt (φ ∘ src) (φ ∘ dst) v).filter (fun d => dartSrc src dst d = v'), h d := by
    intro v' hv'
    rw [Finset.mem_filter] at hv'
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [mem_dartsAt, Finset.mem_filter, dartSrc_comp]
    constructor
    · intro hd
      exact ⟨by rw [hd]; exact hv'.2, hd⟩
    · exact fun hd => hd.2
  rw [Finset.sum_congr rfl key]
  refine (Finset.sum_fiberwise_of_maps_to (g := dartSrc src dst) ?_ h).symm
  intro d hd
  rw [mem_dartsAt, dartSrc_comp] at hd
  simp [hd]

/-- The elementary antisymmetric labelling supported on the edge `e₀`. -/
def edgeBump [DecidableEq E] [AddCommGroup A] (e₀ : E) (c : A) (d : E × Bool) : A :=
  if d.1 = e₀ then (if d.2 then c else -c) else 0

theorem edgeBump_not [DecidableEq E] [AddCommGroup A] (e₀ : E) (c : A) (e : E) (b : Bool) :
    edgeBump e₀ c (e, !b) = -edgeBump e₀ c (e, b) := by
  unfold edgeBump
  cases b <;> by_cases h : e = e₀ <;> simp [h]

theorem sum_dartsAt_edgeBump [Fintype E] [DecidableEq V] [AddCommGroup A] [DecidableEq E]
    (src dst : E → V) (v : V) (e₀ : E) (c : A) :
    ∑ d ∈ dartsAt src dst v, edgeBump e₀ c d =
      (if src e₀ = v then -c else 0) + (if dst e₀ = v then c else 0) := by
  rw [sum_dartsAt, Finset.sum_eq_single e₀]
  · simp [edgeBump]
  · intro e _ he
    simp [edgeBump, he]
  · intro h
    exact absurd (Finset.mem_univ e₀) h

/-- A support-preserving extension of Krachun's Proposition 8 to finite multigraphs with loops
allowed. Let `g` be an antisymmetric labelling of the darts by elements of an abelian group `A`,
supported on a set `S` of edges, whose divergence at every vertex lies in the subgroup `A'`.
There is an `A`-valued flow `z`, supported on `S`, with `z d - g d ∈ A'` for every dart `d`. -/
theorem exists_flow_lift [Fintype E] [DecidableEq V] [AddCommGroup A] [Finite V]
    (A' : AddSubgroup A) (S : Set E) (src dst : E → V)
    (g : E × Bool → A) (hanti : ∀ e b, g (e, !b) = -g (e, b))
    (hsupp : ∀ e b, e ∉ S → g (e, b) = 0)
    (hdiv : ∀ v, ∑ d ∈ dartsAt src dst v, g d ∈ A') :
    ∃ z : E × Bool → A, (∀ e b, z (e, !b) = -z (e, b)) ∧ (∀ e b, e ∉ S → z (e, b) = 0) ∧
      (∀ v, ∑ d ∈ dartsAt src dst v, z d = 0) ∧ ∀ d, z d - g d ∈ A' := by
  classical
  let := Fintype.ofFinite V
  generalize hN : (Finset.univ.filter fun e => e ∈ S ∧ src e ≠ dst e).card = N
  induction N using Nat.strong_induction_on generalizing src dst with
  | _ N ih =>
    by_cases hloop : ∀ e ∈ S, src e = dst e
    · -- every edge of `S` is a loop: `g` itself is a flow
      refine ⟨g, hanti, hsupp, fun v => ?_, fun d => by simp⟩
      rw [sum_dartsAt]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e ∈ S
      · have h1 : g (e, true) = -g (e, false) := hanti e false
        rw [hloop e he, h1]
        split_ifs <;> simp
      · simp [hsupp e _ he]
    · -- contract a non-loop edge `e₀` of `S`
      obtain ⟨e₀, he₀S, hne⟩ : ∃ e₀ ∈ S, src e₀ ≠ dst e₀ := by
        by_contra hcon
        exact hloop fun e he => by_contra fun h => hcon ⟨e, he, h⟩
      set u := src e₀ with hu
      set w := dst e₀ with hw
      set φ : V → V := Function.update id w u with hφ
      have hφw : φ w = u := by simp [hφ]
      have hφne : ∀ x, x ≠ w → φ x = x := fun x hx => by simp [hφ, Function.update_of_ne hx]
      have hφu : φ u = u := hφne u hne
      have hlt : (Finset.univ.filter fun e => e ∈ S ∧ (φ ∘ src) e ≠ (φ ∘ dst) e).card < N := by
        rw [← hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨e₀, ?_, ?_⟩)
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at he ⊢
          exact ⟨he.1, fun h => he.2 (by rw [h])⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he₀S, hne⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, not_and,
            not_not]
          intro _
          rw [← hu, ← hw, hφw, hφu]
      have hdiv' : ∀ v, ∑ d ∈ dartsAt (φ ∘ src) (φ ∘ dst) v, g d ∈ A' := by
        intro v
        rw [sum_dartsAt_comp]
        exact A'.sum_mem fun v' _ => hdiv v'
      obtain ⟨z', hz'anti, hz'supp, hz'div, hz'g⟩ := ih _ hlt (φ ∘ src) (φ ∘ dst) hdiv' rfl
      set F : V → A := fun v => ∑ d ∈ dartsAt src dst v, z' d with hF
      have hFsum : ∀ v, ∑ v' with φ v' = v, F v' = 0 := by
        intro v
        rw [← hz'div v, sum_dartsAt_comp]
      have hFother : ∀ v, v ≠ u → v ≠ w → F v = 0 := by
        intro v hvu hvw
        have hfil : (Finset.univ.filter fun v' => φ v' = v) = {v} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxw : x = w
            · rw [hxw, hφw] at hx
              exact absurd hx.symm hvu
            · rwa [hφne x hxw] at hx
          · rintro rfl
            exact hφne _ hvw
        have := hFsum v
        rwa [hfil, Finset.sum_singleton] at this
      have hFuw : F u + F w = 0 := by
        have hfil : (Finset.univ.filter fun v' => φ v' = u) = {u, w} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxw : x = w
            · exact Or.inr hxw
            · rw [hφne x hxw] at hx
              exact Or.inl hx
          · rintro (rfl | rfl)
            · exact hφu
            · exact hφw
        have := hFsum u
        rwa [hfil, Finset.sum_pair hne] at this
      set δ : A := F w with hδ
      have hδmem : δ ∈ A' := by
        have h1 : δ = ∑ d ∈ dartsAt src dst w, (z' d - g d) + ∑ d ∈ dartsAt src dst w, g d := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by abel
        rw [h1]
        exact A'.add_mem (A'.sum_mem fun d _ => hz'g d) (hdiv w)
      refine ⟨fun d => z' d - edgeBump e₀ δ d, ?_, ?_, ?_, ?_⟩
      · intro e b
        simp only [hz'anti, edgeBump_not]
        abel
      · intro e b he
        have hee : e ≠ e₀ := fun h => he (h ▸ he₀S)
        simp [hz'supp e b he, edgeBump, hee]
      · intro v
        rw [Finset.sum_sub_distrib, sum_dartsAt_edgeBump, ← hu, ← hw]
        change F v - _ = 0
        by_cases hvu : v = u
        · rw [hvu]
          have h1 : ¬ w = u := fun h => hne h.symm
          have h2 : F u = -δ := eq_neg_of_add_eq_zero_left hFuw
          simp [h1, h2]
        · by_cases hvw : v = w
          · rw [hvw]
            simp [hne, hδ]
          · have h1 : ¬ u = v := fun h => hvu h.symm
            have h2 : ¬ w = v := fun h => hvw h.symm
            simp [h1, h2, hFother v hvu hvw]
      · intro d
        have h1 : z' d - edgeBump e₀ δ d - g d = (z' d - g d) - edgeBump e₀ δ d := by abel
        rw [h1]
        refine A'.sub_mem (hz'g d) ?_
        unfold edgeBump
        split_ifs
        · exact hδmem
        · exact A'.neg_mem hδmem
        · exact A'.zero_mem

end SteinEquidissection
