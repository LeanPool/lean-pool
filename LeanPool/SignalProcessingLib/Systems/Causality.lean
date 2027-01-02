/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Superposition

/-!
# Testing causality with zero histories

For a linear system it suffices to test inputs with a zero past. For a
time-invariant linear system a single time origin suffices as well. Both
reductions are proved on the whole time axis with the endpoint included.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T K : Type*} [Ring K] {S : System T K}

theorem Linear.map_sub (h : Linear S) (x y : Signal T K) : S (x - y) = S x - S y := by
  simpa [sub_eq_add_neg] using h 1 (-1) x y

theorem Linear.causal_iff_zero_past [LE T] (h : Linear S) :
    Causal S ↔ ∀ (x : Signal T K) (t : T), (∀ s ≤ t, x s = 0) → S x t = 0 := by
  constructor
  · intro hc x t hx
    rw [hc x 0 t hx, h.map_zero]
    rfl
  · intro hz x y t he
    have hh := hz (x - y) t (fun s hs => sub_eq_zero.mpr (he s hs))
    rwa [h.map_sub, Pi.sub_apply, sub_eq_zero] at hh

theorem Linear.causal_iff_at_zero [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    (h : Linear S) (ht : TimeInvariant S) :
    Causal S ↔ ∀ x : Signal T K, (∀ s ≤ 0, x s = 0) → S x 0 = 0 := by
  rw [h.causal_iff_zero_past]
  constructor
  · exact fun hp x hx => hp x 0 hx
  · intro hz x t hx
    have hh : ∀ s ≤ 0, shift (-t) x s = 0 := by
      intro s hs
      rw [shift, sub_neg_eq_add]
      exact hx _ (add_le_of_nonpos_left hs)
    have he := hz (shift (-t) x) hh
    rw [ht] at he
    simpa [shift] using he

/-- A time-varying bias and its opposite can cancel in cascade. -/
def addBias (b : Signal T K) : System T K := fun x => x + b

theorem cascade_opposite_bias (b : Signal T K) : cascade (addBias b) (addBias (-b)) = id := by
  funext x
  simp [cascade, addBias]

theorem not_linear_addBias {b : Signal T K} (hb : b ≠ 0) : ¬ Linear (addBias b) := by
  intro h
  exact hb (by simpa [addBias] using h.map_zero)

theorem timeInvariant_addBias_iff [AddGroup T] (b : Signal T K) :
    TimeInvariant (addBias b) ↔ ∀ t, b t = b 0 := by
  constructor
  · intro h t
    have he := congrFun (h t 0) t
    simpa [addBias, shift] using he
  · intro h d x
    funext t
    simp only [addBias, shift, Pi.add_apply, h t, h (t - d)]

end SignalProcessingLib
