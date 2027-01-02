/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Basic

/-!
# Even and odd parts

The decomposition works for real and complex signals. Its only use of division
is division by two in a field of characteristic zero.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T K : Type*} [InvolutiveNeg T] [Field K]

/-- The signal component unchanged by time reversal. -/
def evenPart (x : Signal T K) : Signal T K := fun t => (x t + x (-t)) / 2

/-- The signal component negated by time reversal. -/
def oddPart (x : Signal T K) : Signal T K := fun t => (x t - x (-t)) / 2

theorem evenPart_even (x : Signal T K) : Function.Even (evenPart x) := by
  intro t
  simp [evenPart, add_comm]

theorem oddPart_odd (x : Signal T K) : Function.Odd (oddPart x) := by
  intro t
  simp only [oddPart, neg_neg, ← neg_div, neg_sub]

variable [CharZero K]

theorem evenPart_add_oddPart (x : Signal T K) : evenPart x + oddPart x = x := by
  funext t
  simp only [Pi.add_apply, evenPart, oddPart]
  ring

/-- Any decomposition into even and odd components gives the canonical pair. -/
theorem even_odd_unique {x e o : Signal T K} (he : Function.Even e)
    (ho : Function.Odd o) (hx : e + o = x) : e = evenPart x ∧ o = oddPart x := by
  subst x
  constructor <;> funext t <;>
    simp only [evenPart, oddPart, Pi.add_apply, he t, ho t] <;> ring

end SignalProcessingLib
