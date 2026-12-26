/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.RootedForests
public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceSpaces

/-! # Independent changes of edge orientation
The same mask is used on the two networks for signed duality; unoriented
geometry and the electrical energy do not depend on the mask. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V U E : Type*}

/-- Reverse exactly the edges marked true, retaining their indices. -/
def Network.reorient (G : Network V E) (m : E → Bool) : Network V E where
  tail e := if m e then G.head e else G.tail e
  head e := if m e then G.tail e else G.head e

theorem Network.reorient_current (G : Network V E) (m : E → Bool) (p : V → ℝ) (e : E) :
    (G.reorient m).current p e = (if m e then -G.current p e else G.current p e) := by
  cases h : m e <;> simp [Network.reorient, Network.current, h]

theorem Network.reorient_abs_current (G : Network V E) (m : E → Bool) (p : V → ℝ) (e : E) :
    |(G.reorient m).current p e| = |G.current p e| := by
  rw [G.reorient_current]
  cases h : m e <;> simp

theorem Network.reorient_active_iff (G : Network V E) (m : E → Bool) (p : V → ℝ) (e : E) :
    (G.reorient m).current p e ≠ 0 ↔ G.current p e ≠ 0 := by
  rw [G.reorient_current]
  cases h : m e <;> simp

theorem Network.reorient_twice (G : Network V E) (m : E → Bool) :
    (G.reorient m).reorient m = G := by
  cases G with
  | mk tail head =>
    have ht : (((Network.mk tail head).reorient m).reorient m).tail = tail := by
      funext e
      cases h : m e <;> simp [Network.reorient, h]
    have hh : (((Network.mk tail head).reorient m).reorient m).head = head := by
      funext e
      cases h : m e <;> simp [Network.reorient, h]
    exact congrArg₂ Network.mk ht hh

theorem Network.reorient_reaches_forward (G : Network V E) (m : E → Bool) {a b : V}
    (h : G.Reaches a b) : (G.reorient m).Reaches a b := by
  apply G.reaches_transfer_of_edgePaths (G.reorient m) _ h
  intro e
  apply Relation.ReflTransGen.single
  cases hm : m e
  · exact Or.inl ⟨e, by simp [Network.reorient, hm], by simp [Network.reorient, hm]⟩
  · exact Or.inr ⟨e, by simp [Network.reorient, hm], by simp [Network.reorient, hm]⟩

theorem Network.reorient_reaches_iff (G : Network V E) (m : E → Bool) (a b : V) :
    (G.reorient m).Reaches a b ↔ G.Reaches a b := by
  constructor
  · intro h
    have hh := (G.reorient m).reorient_reaches_forward m h
    rw [G.reorient_twice] at hh
    exact hh
  · exact G.reorient_reaches_forward m

theorem Network.reorient_connected_iff (G : Network V E) (m : E → Bool) :
    (G.reorient m).connectivityGraph.Connected ↔ G.connectivityGraph.Connected := by
  constructor
  · intro h
    exact { nonempty := h.nonempty, preconnected := fun a b =>
      (G.connectivityGraph_reachable a b).mpr ((G.reorient_reaches_iff m a b).mp
        (((G.reorient m).connectivityGraph_reachable a b).mp (h.preconnected a b))) }
  · intro h
    exact { nonempty := h.nonempty, preconnected := fun a b =>
      ((G.reorient m).connectivityGraph_reachable a b).mpr ((G.reorient_reaches_iff m a b).mpr
        ((G.connectivityGraph_reachable a b).mp (h.preconnected a b))) }

theorem Network.reorient_incidence (G : Network V E) (m : E → Bool)
    (R : Type*) [Ring R] (v : V) (e : E) :
    (G.reorient m).incidence R v e = (if m e then -G.incidence R v e else G.incidence R v e) := by
  classical
  cases h : m e <;> simp [Network.incidence, Network.reorient, h]

end Theorie.Reseaux
