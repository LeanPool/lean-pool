/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Lean

/-! A62U5-004, DRE8 §§2–3: algebra of a movable boost trace.
The rank-one boost decomposition of actual ports is not assumed to follow
from formalized geometry here. All ring quantities below are unrestricted. -/

@[expose] public section

namespace A62U5.Verify
open Lean.Grind

variable {R : Type} [CommRing R]

/-- Reciprocal multipliers of the two axis light rays; eta may have either sign. -/
def boost (a b eta r s : R) (k : Nat) : R := a*r^k + b*s^k + eta

theorem boost_fourpoint (a b eta r s : R) (hrs : r*s=1) (k : Nat) :
    boost a b eta r s (k+3) - boost a b eta r s k =
    (1+r+s)*(boost a b eta r s (k+2) - boost a b eta r s (k+1)) := by
  simp only [boost, Semiring.pow_succ]
  grind only

/-- Pointwise trace elimination never extends the genericity field by the trace. -/
theorem eliminate_trace {n d : Nat → R} (τ : R) {i k : Nat}
    (hi : n i = τ * d i) (hk : n k = τ * d k) : n i * d k = n k * d i := by
  rw [hi, hk]
  grind only

/-- Restricted family version: only the host cross-products must have faithful
evaluation. The guest trace is an arbitrary scalar at the single observed point. -/
theorem lift_adaptive_trace {X : Type} {p : X} {ι : Type}
    (n d : ι → X → R) (τ : R)
    (realized : ∀ i, n i p = τ * d i p)
    (faithful : ∀ i k, n i p * d k p = n k p * d i p →
       ∀ z, n i z * d k z = n k z * d i z) :
    ∀ i k z, n i z * d k z = n k z * d i z := by
  intro i k
  apply faithful
  rw [realized i, realized k]
  grind only



end A62U5.Verify
