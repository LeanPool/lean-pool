/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Fast
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperExp
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Bands

/-! # Testing the contribution from the longer supports

At cap `15/4`, the square factor `M²/8` is `225/128`. We use a large
common scale so that no change of slope is needed to keep the rounding
error small at large cycle counts.
-/

public section

namespace LiebAll.Cycles.Bands

/-- A pair `(u,e)` denotes `u / 10^e`. Short coefficients start at degree
one and the energy list starts at support 21. -/
structure Targets where
  /-- The decimal encodings of the coefficient allowances for the short-support prefix. -/
  short : List (ℕ × ℕ)
  /-- The decimal encodings of the support-energy bounds beyond the prefix. -/
  energy : List (ℕ × ℕ)

/-- Decodes and rounds up the allowance for the short contribution at coefficient k. -/
@[expose] def Targets.head (t : Targets) (k : ℕ) :=
  let p := t.short[k-1]?.getD (0,0)
  ceilDiv (units * p.1) (10^p.2)

/-- The numerator and decimal exponent of the target at support size l. -/
@[expose] def Targets.cost (t : Targets) (l : ℕ) :=
  t.energy[l-21]?.getD (0,0)

/-- The scaled matching factor, rounded upwards. -/
@[expose] def multiplier (m k : ℕ) : ℕ :=
  let j := m/2
  ceilDiv (units * 128^k * j.descFactorial k) (225^k * j^k)

/-- Cost for one support and cycle count. -/
@[expose] def term (t : Targets) (m k l : ℕ) : ℕ :=
  if 21 ≤ l ∧ 2*k ≤ l then
    let e := t.cost l
    rootBound (fastWeight l k * multiplier m k ^ 2 * (e.1 * 225^l))
      (10^e.2 * 128^l * l.factorial)
  else 0

/-- The coefficient cost accumulated through support size l. -/
@[expose] def partialCost (t : Targets) (m k : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => partialCost t m k l + term t m k (l+1)

/-- Checks that the full coefficient cost does not exceed the band's allowance. -/
@[expose] def accepts (d : Band) (t : Targets) (i : ℕ) : Bool :=
  decide (t.head (i+1) + partialCost t d.top (i+1) d.top ≤ d.coeffs[i]?.getD 0)

/-- Split the comparison into arbitrary ranges of cycle counts. -/
@[expose] def checks (d : Band) (t : Targets) (i : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => checks d t i j && accepts d t (i+j)

theorem checks_iff (d : Band) (t : Targets) (i n : ℕ) :
    checks d t i n = true ↔ ∀ j, i ≤ j → j < i+n → accepts d t j = true := by
  induction n with
  | zero => simp only [checks, add_zero, true_iff]; intro j hj hj'; omega
  | succ n ih =>
    rw [checks, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨h,he⟩ j hj hj'
      by_cases h' : j = i+n
      · exact h' ▸ he
      · exact h j hj (by omega)
    · intro h
      exact ⟨fun j hj hj' => h j hj (by omega),h _ (by omega) (by omega)⟩

end LiebAll.Cycles.Bands
