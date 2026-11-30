/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import LeanPool.Hilbert16.Proof.Certificate.IntervalSquare

/-!
# Repeated directed squaring of a nonnegative interval

Source: `literature/source/verify_template.py`, lines 73–74; repeated-squaring
reconstruction in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1,
line 396. DAG node: `R01_IteratedIntervalSquare`.

This module states the loop invariant for the existing `squareIterate` at the
independent checker's fixed scale `2 ^ 960`. The exponent is a natural number,
and the enclosure is uniform over every real value in the input interval.
No exponential identity, Taylor bound, or certificate acceptance is assumed.
The source-level count of square updates follows from the existing recursion;
it is not a claim about machine instructions. The independent witness is not
identified with the manuscript's missing original attachment.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Repeated directed squares preserve order and nonnegativity and enclose the iterated power.

Source: `literature/source/verify_template.py`, lines 73–74, and manuscript §4.1,
line 396. DAG node: `R01_IteratedIntervalSquare`. The following induction elaborates
the source loop, using the separately tasked single-square result `R01_IntervalSquare`.

Proof. Fix an ordered input X with nonnegative lower endpoint, and put
Y_k = squareIterate k X. Induct on k with the simultaneous invariant that both
integer endpoints of Y_k are nonnegative, Y_k is ordered, and for every real y
enclosed by X, Y_k encloses y^(2^k). All powers here have natural exponents.

At k = 0, the recursion gives Y_0 = X. Its lower endpoint is nonnegative by
hypothesis and its upper endpoint is nonnegative by transitivity with X.Ordered.
Its orderedness is the other hypothesis. Since 2^0 = 1 and y^1 = y, the supplied
enclosure of each y proves the enclosure clause. In particular y = 0 has exponent
1 at this stage, so there is no exceptional zero-to-the-zero-power case.

At a successor, the induction hypothesis gives an ordered nonnegative Y_k, exactly
the domain hypotheses of R01_IntervalSquare. That result gives nonnegative endpoints
and orderedness of square Y_k, which is Y_(k+1) by the recursion. For any real y
enclosed by X, the induction hypothesis encloses z = y^(2^k) in Y_k. The enclosure
clause of R01_IntervalSquare then encloses z^2 in square Y_k. The natural-power
identity pow_mul, read backwards, gives (y^(2^k))^2 = y^((2^k)*2), and pow_succ
at the natural base 2 gives (2^k)*2 = 2^(k+1). Rewriting proves the required
enclosure for Y_(k+1). This argument uses no division by y and also applies to y = 0.
Induction establishes all clauses at the arbitrary requested r.

To match the source loop, before any update its state is X = Y_0. Each update
maps (lo,hi) to (lo^2 / scale, ceilDiv (hi^2) scale), precisely square, and hence
maps Y_k to Y_(k+1). Induction on the number of completed updates identifies its
state after r updates with squareIterate r X. The zero recursion contains no
square call, and its successor adds one to the k calls in the recursive subterm,
so it specifies exactly r updates and terminates for every natural r.

Zero endpoints and endpoint values of y are allowed. In particular (0,0) stays
(0,0), while the positive singleton (1,1) squares to (0,1), so neither strict
positivity nor preservation of singleton width is asserted. The input sign
hypothesis is essential: (-scale,scale) contains zero but its directed square
is (scale,scale), which fails to enclose zero squared. There is no upper bound
on r, the endpoint magnitudes, or the interval width.
-/
theorem squareIterate_correct (X : ScaledInterval) (hX : X.Ordered) (hnonneg : 0 ≤ X.1)
    (r : ℕ) :
    let Y := squareIterate r X
    0 ≤ Y.1 ∧ 0 ≤ Y.2 ∧ Y.Ordered ∧
      ∀ y : ℝ, X.Encloses y → Y.Encloses (y ^ ((2 : ℕ) ^ r)) := by
  induction r with
  | zero =>
      refine ⟨hnonneg, le_trans hnonneg hX, hX, ?_⟩
      intro y hy
      simpa only [squareIterate, pow_zero, pow_one] using hy
  | succ r ih =>
      obtain ⟨hl, _, hordered, hencloses⟩ := ih
      obtain ⟨hl', hu', hordered', hsquare⟩ :=
        interval_square (squareIterate r X) hordered hl
      refine ⟨hl', hu', hordered', ?_⟩
      intro y hy
      change (square (squareIterate r X)).Encloses (y ^ (2 ^ (r + 1)))
      rw [pow_succ (2 : ℕ), pow_mul]
      exact (hsquare (y ^ (2 ^ r)) (hencloses y hy)).2

end Hilbert16.Certificate.IntervalProgram
