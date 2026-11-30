/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Signed directed division for the independent certificate

Source: `literature/source/verify_template.py`, lines 17–18, 28, 45, 64–65, 72 and 74.
DAG node: `R01_DirectedDivision`.

The checker uses integer Euclidean division for its lower rounding and the existing
`ceilDiv` for its upper rounding. The specification below records the full signed
arithmetic interface, including strict unit-width bounds and exact integer thresholds.
It imposes positivity only on the denominator, except in the explicit numerator-sign
consequences. The real floor and ceiling identify the raw integer computations; they
do not replace the checker's definitions. No interval or exponential correctness
theorem is needed to state this interface.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Complete directed-division specification for the existing integer operations.

Source: `literature/source/verify_template.py`, lines 17–18 and the rounding calls
at lines 28, 45, 64–65, 72 and 74; DAG node `R01_DirectedDivision`.
All fields are propositions. In particular this structure introduces no new arithmetic data.
-/
structure DirectedDivisionCorrect : Prop where
  /-- Source downward divisions: integer division is the floor of the real quotient. -/
  floor_eq : ∀ (n d : ℤ), 0 < d → n / d = Int.floor ((n : ℝ) / (d : ℝ))
  /-- Source lines 17–18: the existing negated quotient is the real ceiling. -/
  ceil_eq : ∀ (n d : ℤ), 0 < d → ceilDiv n d = Int.ceil ((n : ℝ) / (d : ℝ))
  /-- Source downward rounding: weak lower and strict upper bounds, even for negative n. -/
  floor_bounds : ∀ (n d : ℤ), 0 < d →
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
      (n : ℝ) / (d : ℝ) < ((n / d : ℤ) : ℝ) + 1
  /-- Source upward rounding: strict lower and weak upper bounds. -/
  ceil_bounds : ∀ (n d : ℤ), 0 < d →
    (ceilDiv n d : ℝ) - 1 < (n : ℝ) / (d : ℝ) ∧
      (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ)
  /-- Source lines 64–65: exact integer comparisons for both rounded terms. -/
  thresholds : ∀ (n d k : ℤ), 0 < d →
    (k ≤ n / d ↔ k * d ≤ n) ∧ (ceilDiv n d ≤ k ↔ n ≤ k * d)
  /-- Source lines 64–65: each rounding preserves numerator order at fixed positive d. -/
  monotone : ∀ d : ℤ, 0 < d →
    Monotone (fun n : ℤ ↦ n / d) ∧ Monotone (fun n : ℤ ↦ ceilDiv n d)
  /-- Source positive products and reciprocal terms have ordered nonnegative roundings. -/
  nonneg : ∀ (n d : ℤ), 0 ≤ n → 0 < d →
    0 ≤ n / d ∧ n / d ≤ ceilDiv n d
  /-- Source line 65: upward rounding of a positive numerator is at least one. -/
  ceil_pos : ∀ (n d : ℤ), 0 < n → 0 < d → 1 ≤ ceilDiv n d

/-- Signed directed division is correct for every strictly positive integer denominator.

Source: `literature/source/verify_template.py`, lines 17–18, 28, 45, 64–65, 72 and 74.
DAG node: `R01_DirectedDivision`. The source gives the formulas; the following proof
elaborates their arithmetic justification using its three Mathlib proof dependencies.

Proof. Fix arbitrary integers n,d with d > 0 and put q = n / d, c = ceilDiv n d,
and r = (n : real) / (d : real). The cast of d is strictly positive. First the floor
characterization applied to n <= n < n+1 gives floor(n : real) = n. Apply
`Int.floor_div_cast_of_nonneg` at the real integer cast n and denominator d to get
floor(r) = q. The equivalence `Int.floor_eq_iff` then gives q <= r < q+1, in real
casts. The numerator is unrestricted throughout this argument.

Apply the same result to -n and put qminus = (-n) / d. Its real quotient is -r,
so qminus <= -r < qminus+1. Negating these inequalities and using the existing
definition c = -qminus gives c-1 < r <= c. By `Int.ceil_eq_iff`, ceil(r) = c.
This proves both identification fields and both unit-width bounds, including at
integral quotients, where the two rounded values agree.

For any integer k, k <= q implies (k : real) <= r. Conversely, if (k : real) <= r
but q < k, integer discreteness gives q+1 <= k, contradicting r < q+1. Thus
k <= q iff (k : real) <= r, equivalently k*d <= n after multiplication by positive d
and reflection of integer casts. Likewise c <= k implies r <= (k : real). If the
latter holds but k < c, discreteness gives k <= c-1, contradicting c-1 < r. Hence
c <= k iff r <= (k : real), equivalently n <= k*d. These are exact thresholds.

To prove monotonicity fix d > 0 and n <= m. Let qn = n/d and cm = ceilDiv m d.
The floor threshold gives qn*d <= n <= m, so qn <= m/d. The ceiling threshold
gives m <= cm*d, hence n <= cm*d and ceilDiv n d <= cm. Thus both functions
are monotone on all integer numerators.

If n >= 0, the floor threshold at k = 0 gives 0 <= q. The real bounds q <= r <= c
give q <= c by reflection of integer casts, proving the nonnegative field. If
n > 0, then r > 0 and r <= c, so c is a positive integer and therefore 1 <= c.
No positive lower bound for q is asserted: n = 1, d = 2 gives q = 0, c = 1.
-/
theorem directedDivision_correct : DirectedDivisionCorrect := by
  have hfloor (n d : ℤ) (hd : 0 < d) : n / d = ⌊(n : ℝ) / (d : ℝ)⌋ := by
    simpa only [Int.floor_intCast] using
      (Int.floor_div_cast_of_nonneg hd.le (n : ℝ)).symm
  have hceil (n d : ℤ) (hd : 0 < d) : ceilDiv n d = ⌈(n : ℝ) / (d : ℝ)⌉ := by
    rw [ceilDiv, hfloor (-n) d hd, Int.cast_neg, neg_div, Int.floor_neg, neg_neg]
  have hfloor_bounds (n d : ℤ) (hd : 0 < d) :
      ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) ∧
        (n : ℝ) / (d : ℝ) < ((n / d : ℤ) : ℝ) + 1 :=
    Int.floor_eq_iff.mp (hfloor n d hd).symm
  have hceil_bounds (n d : ℤ) (hd : 0 < d) :
      (ceilDiv n d : ℝ) - 1 < (n : ℝ) / (d : ℝ) ∧
        (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ) :=
    Int.ceil_eq_iff.mp (hceil n d hd).symm
  have hthresholds (n d k : ℤ) (hd : 0 < d) :
      (k ≤ n / d ↔ k * d ≤ n) ∧ (ceilDiv n d ≤ k ↔ n ≤ k * d) := by
    constructor
    · rw [hfloor n d hd, Int.le_floor, le_div_iff₀ (Int.cast_pos.mpr hd),
        ← Int.cast_mul, Int.cast_le]
    · rw [hceil n d hd, Int.ceil_le, div_le_iff₀ (Int.cast_pos.mpr hd),
        ← Int.cast_mul, Int.cast_le]
  refine ⟨hfloor, hceil, hfloor_bounds, hceil_bounds, hthresholds, ?_, ?_, ?_⟩
  · intro d hd
    constructor
    · intro n m hnm
      exact (hthresholds m d (n / d) hd).1.mpr
        (((hthresholds n d (n / d) hd).1.mp le_rfl).trans hnm)
    · intro n m hnm
      exact (hthresholds n d (ceilDiv m d) hd).2.mpr
        (hnm.trans ((hthresholds m d (ceilDiv m d) hd).2.mp le_rfl))
  · intro n d hn hd
    constructor
    · exact (hthresholds n d 0 hd).1.mpr (by simpa only [zero_mul] using hn)
    · exact Int.cast_le.mp ((hfloor_bounds n d hd).1.trans (hceil_bounds n d hd).2)
  · intro n d hn hd
    rw [hceil n d hd, Int.one_le_ceil_iff]
    exact div_pos (Int.cast_pos.mpr hn) (Int.cast_pos.mpr hd)

end Hilbert16.Certificate.IntervalProgram
