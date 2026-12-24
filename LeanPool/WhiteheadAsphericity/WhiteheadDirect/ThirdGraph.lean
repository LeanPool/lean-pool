/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Thirds

/-!
# Subdivision eliminates loops and parallel edges

Insert two private vertices on every edge. Every resulting edge is
determined even by its unordered pair of endpoints, including for loops.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.WeakGraph

variable {V E X : Type*} [TopologicalSpace X] (a b : E → V)

/-- The starting node of a specified third of an original edge. -/
def fromV (u : E × Fin 3) : V ⊕ E × Bool :=
  if u.2 = 0 then .inl (a u.1) else .inr (u.1, decide (u.2 = 2))

/-- The ending node of a specified third of an original edge. -/
def toV (u : E × Fin 3) : V ⊕ E × Bool :=
  if u.2 = 2 then .inl (b u.1) else .inr (u.1, decide (u.2 = 1))

theorem distinct (u : E × Fin 3) : fromV a u ≠ toV b u := by
  rcases u with ⟨e, i⟩
  fin_cases i <;> simp [fromV, toV]

theorem unique (u w : E × Fin 3) :
    fromV a u = fromV a w → toV b u = toV b w → u = w := by
  rcases u with ⟨e, i⟩
  rcases w with ⟨f, j⟩
  fin_cases i <;> fin_cases j <;> simp [fromV, toV]
  tauto

theorem irreversible (u w : E × Fin 3) :
    fromV a u = toV b w → toV b u ≠ fromV a w := by
  rcases u with ⟨e, i⟩
  rcases w with ⟨f, j⟩
  fin_cases i <;> fin_cases j <;> simp [fromV, toV]

variable {a b} (G : WeakGraph a b X)

/-- Evaluate an original or added subdivision vertex in the underlying space. -/
def node : V ⊕ E × Bool → X := Sum.elim G.pt fun p => G.arc p.1 (cut p.2)

theorem node_injective : Function.Injective G.node := by
  rintro (v|⟨e, i⟩) (w|⟨f, j⟩) h
  · exact congrArg Sum.inl (G.pinj h)
  · exact (not_or.mpr (middle_nonempty j) (G.away f _ v h.symm)).elim
  · exact (not_or.mpr (middle_nonempty i) (G.away e _ w h)).elim
  · obtain ⟨rfl, he⟩ := G.disj e f (cut i) (cut j) (middle_nonempty i).1 (middle_nonempty i).2 h
    rw [cut_inj he]

/-- Replace every characteristic edge path with its three consecutive thirds. -/
def subdivide : WeakGraph (fromV a) (toV b) X where
  pt := G.node
  arc u := (G.arc u.1).comp (third u.2)
  zero := by
    rintro ⟨e, i⟩
    fin_cases i
    · exact (congrArg (G.arc e) third_start).trans (G.zero e)
    · rfl
    · rfl
  one := by
    rintro ⟨e, i⟩
    fin_cases i
    · exact congrArg (G.arc e) (show third 0 1 = cut false from Subtype.ext (by norm_num
      [cut, third]))
    · exact congrArg (G.arc e) (show third 1 1 = cut true from Subtype.ext (by norm_num
      [cut, third]))
    · exact (congrArg (G.arc e) third_end).trans (G.one e)
  pinj := G.node_injective
  away := by
    rintro ⟨e, i⟩ s v h
    by_contra hn
    obtain ⟨h0, h1⟩ := not_or.mp hn
    have hu := third_interior i s h0 h1
    rcases v with v|⟨f, j⟩
    · exact not_or.mpr hu (G.away e _ v h)
    · have he := (G.disj e f (third i s) (cut j) hu.1 hu.2 h).2
      exact h0 (third_disj i _ s 0 h0 h1 he).2
  disj := by
    rintro ⟨e, i⟩ ⟨f, j⟩ s t h0 h1 h
    have hu := third_interior i s h0 h1
    obtain ⟨rfl, he⟩ := G.disj e f (third i s) (third j t) hu.1 hu.2 h
    obtain ⟨rfl, rfl⟩ := third_disj i j s t h0 h1 he
    exact ⟨rfl, rfl⟩
  cover := by
    intro x
    rcases G.cover x with ⟨v, rfl⟩|⟨e, t, rfl⟩
    · exact .inl ⟨.inl v, rfl⟩
    · obtain ⟨k, s, rfl⟩ := third_onto t
      exact .inr ⟨(e, k), s, rfl⟩
  closed := by
    intro A h
    exact G.closed A fun e => third_quotient.isCoinducing.isClosed_preimage.mp
      (isClosed_sigma_iff.mpr fun i => h (e, i))

theorem subdivide_stable (R : Set X)
    (stable : ∀ e s, s ≠ 0 → s ≠ 1 → G.arc e s ∈ R → ∀ t, G.arc e t ∈ R)
    (u : E × Fin 3) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    G.subdivide.arc u t ∈ R ↔ G.subdivide.pt (fromV a u) ∈ R ∧ G.subdivide.pt (toV b u) ∈ R := by
  rw [← G.subdivide.zero, ← G.subdivide.one]
  rcases u with ⟨e, i⟩
  change G.arc e (third i t) ∈ R ↔ G.arc e (third i 0) ∈ R ∧ G.arc e (third i 1) ∈ R
  constructor
  · intro h
    have hi := third_interior i t h0 h1
    exact ⟨stable e _ hi.1 hi.2 h _, stable e _ hi.1 hi.2 h _⟩
  · rintro ⟨hl, hr⟩
    fin_cases i
    · have hm : third 0 1 = cut false := Subtype.ext (by norm_num [cut, third])
      have hi := middle_nonempty false
      rw [← hm] at hi
      exact stable e _ hi.1 hi.2 hr _
    · have hi := middle_nonempty false
      exact stable e _ hi.1 hi.2 hl _
    · have hi := middle_nonempty true
      exact stable e _ hi.1 hi.2 hl _

end WhiteheadDirect.WeakGraph
