/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Energy

/-! # Dirichlet -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E : Type*}

/-- An edge in the given orientation. -/
def Network.Step (G : Network V E) (a b : V) : Prop :=
  ∃ e : E, G.tail e = a ∧ G.head e = b

/-- Adjacency forgetting the orientation of the edges. -/
def Network.Adj (G : Network V E) (a b : V) : Prop :=
  G.Step a b ∨ G.Step b a

/-- Reachability along edges in either direction. -/
def Network.Reaches (G : Network V E) (a b : V) : Prop :=
  Relation.ReflTransGen G.Adj a b

/-- Current is linear with respect to subtraction of potentials. -/
theorem Network.current_sub (G : Network V E) (u w : V → ℝ) (e : E) :
    G.current (fun v => u v - w v) e = G.current u e - G.current w e := by
  unfold Network.current
  ring

/-- Divergence is linear with respect to subtraction of potentials. -/
theorem Network.divergence_sub [Fintype E] (G : Network V E)
    (u w : V → ℝ) (a : V) :
    G.divergence (fun v => u v - w v) a =
      G.divergence u a - G.divergence w a := by
  classical
  have ht (e : E) :
      (if G.tail e = a then G.current (fun v => u v - w v) e else 0) =
        (if G.tail e = a then G.current u e else 0) -
        (if G.tail e = a then G.current w e else 0) := by
    by_cases h : G.tail e = a <;> simp [h, Network.current_sub]
  have hh (e : E) :
      (if G.head e = a then G.current (fun v => u v - w v) e else 0) =
        (if G.head e = a then G.current u e else 0) -
        (if G.head e = a then G.current w e else 0) := by
    by_cases h : G.head e = a <;> simp [h, Network.current_sub]
  simp only [Network.divergence, ht, hh, Finset.sum_sub_distrib]
  ring

/-- A potential with zero current is constant along any undirected path. -/
theorem Network.potential_eq_of_reaches (G : Network V E) (u : V → ℝ)
    (hz : ∀ e : E, G.current u e = 0) {a b : V} (h : G.Reaches a b) :
    u a = u b := by
  change Relation.ReflTransGen G.Adj a b at h
  refine h.head_induction_on rfl ?_
  intro x y hxy _ ih
  have heq : u x = u y := by
    change G.Step x y ∨ G.Step y x at hxy
    rcases hxy with ⟨e, he, hf⟩ | ⟨e, he, hf⟩
    · have hc := hz e
      unfold Network.current at hc
      rw [he, hf] at hc
      exact sub_eq_zero.mp hc
    · have hc := hz e
      unfold Network.current at hc
      rw [he, hf] at hc
      exact (sub_eq_zero.mp hc).symm
  exact heq.trans ih

/-- Every vertex reachable from a boundary is determined by the boundary
    potential and by the divergences outside the boundary. -/
theorem Network.dirichlet_unique [Finite V] [Fintype E] (G : Network V E)
    (B : Set V) (u w : V → ℝ)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b)
    (hB : ∀ a ∈ B, u a = w a)
    (hD : ∀ a : V, a ∉ B → G.divergence u a = G.divergence w a) :
    u = w := by
  classical
  let := Fintype.ofFinite V
  let d : V → ℝ := fun a => u a - w a
  have henergy : G.energy d = 0 := by
    rw [G.energy_eq_sum_mul_divergence]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ B
    · have hzero : d a = 0 := sub_eq_zero.mpr (hB a ha)
      rw [hzero, zero_mul]
    · have hzero : G.divergence d a = 0 := by
        change G.divergence (fun v => u v - w v) a = 0
        rw [G.divergence_sub, hD a ha, sub_self]
      rw [hzero, mul_zero]
  have hcurrent := (G.energy_eq_zero_iff d).mp henergy
  funext a
  obtain ⟨b, hb, hab⟩ := hreach a
  have hd := G.potential_eq_of_reaches d hcurrent hab
  change u a - w a = u b - w b at hd
  linarith [hB b hb]

/-- Positive currents and nonnegative divergence force an outgoing edge
    at any vertex with an incoming edge or strictly positive divergence. -/
theorem Network.exists_tail_of_flux [Fintype E] (G : Network V E)
    (u : V → ℝ) (a : V) (hpos : ∀ e : E, 0 < G.current u e)
    (hd : 0 ≤ G.divergence u a)
    (ha : (∃ e : E, G.head e = a) ∨ 0 < G.divergence u a) :
    ∃ e : E, G.tail e = a := by
  classical
  by_contra hn
  have hnone (e : E) : G.tail e ≠ a := fun h => hn ⟨e, h⟩
  have heq : G.divergence u a =
      -(∑ e : E, if G.head e = a then G.current u e else 0) := by
    simp [Network.divergence, hnone]
  have hnon (e : E) : 0 ≤ (if G.head e = a then G.current u e else 0) := by
    by_cases h : G.head e = a <;> simp [h, (hpos e).le]
  have hsum : 0 ≤ ∑ e : E, if G.head e = a then G.current u e else 0 :=
    Finset.sum_nonneg (fun e _ => hnon e)
  rcases ha with ⟨e, he⟩ | hp
  · have hb : (if G.head e = a then G.current u e else 0) ≤
        ∑ i : E, if G.head i = a then G.current u i else 0 :=
      Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_univ e)
    rw [ite_eq_left he] at hb
    linarith [hpos e]
  · linarith

end Theorie.Reseaux
