/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import Mathlib.Analysis.Complex.Exponential
public import LeanPool.Hilbert16.Proof.Certificate.ExpCutoff
public import LeanPool.Hilbert16.Proof.Certificate.IntervalReciprocal
public import LeanPool.Hilbert16.Proof.Certificate.IteratedIntervalSquare
public import LeanPool.Hilbert16.Proof.Certificate.ExpEndpointLift

/-!
# Reconstruction of interval exponential enclosures

Source: `literature/source/verify_template.py`, lines 48–59 and 71–81;
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 392–396.
DAG node: `R01_ExpReconstruction`.

This is the reconstruction interface for the actual independent 960-bit checker. It
reuses the landed interval interpretation, reciprocal, square iteration and special
branches. The signed reconstruction accepts any enclosed reduced exponential with lower
integer endpoint at least `scale`; obtaining that enclosure from the Taylor loop is a
separate obligation. The generic endpoint clause takes explicit point-enclosure premises
and can subsequently be instantiated with `expAt` without circularly assuming its
correctness here.

The specification is a proposition, and its correctness theorem takes no global analytic
or certificate-success hypothesis. The proof dependencies that are not yet stated are
`R01_ExpCutoff`, `R01_IntervalReciprocal`, `R01_IteratedIntervalSquare` and
`R01_ExpEndpointLift`. The original manuscript's missing 320-bit attachment is not
identified with this independent program.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

/-- Zero, cutoff, signed reconstruction and endpoint lifting for the independent checker.
Source: `verify_template.py`, lines 48–59 and 71–81; DAG `R01_ExpReconstruction`.
All intervals use the existing fixed denominator `scale = 2 ^ 960`. The output of
`squareIterate r` involves exactly `r` squares by its structural definition; no separate
termination hypothesis on that iteration is required. -/
structure ExpReconstructionSpec : Prop where
  /-- Source lines 49–50: exact zero returns an ordered nonnegative singleton at one. -/
  zero : expAt 0 = (scale, scale) ∧
    0 ≤ (expAt 0).1 ∧ (expAt 0).Ordered ∧ (expAt 0).Encloses (Real.exp 0)
  /-- Source lines 51–53: the inclusive negative cutoff returns a tiny positive enclosure. -/
  cutoff : ∀ x : ℤ, x ≤ -(bits : ℤ) * scale →
    let v := Real.exp ((x : ℝ) / (scale : ℝ))
    expAt x = (0, 1) ∧ 0 < v ∧ v < 1 / (scale : ℝ) ∧
      0 ≤ (expAt x).1 ∧ (expAt x).Ordered ∧ (expAt x).Encloses v
  /-- Source lines 56–59 and 71–75: one optional reciprocal precedes all `r` squares.
  Both original interval endpoints are positive, so the two reciprocal denominators are
  valid. The squared output only needs nonnegative endpoints. -/
  reconstruct : ∀ (x : ℤ) (r : ℕ) (X : ScaledInterval),
    x ≠ 0 → scale ≤ X.1 → X.Ordered →
    X.Encloses (Real.exp ((x.natAbs : ℝ) / ((scale : ℝ) * (2 : ℝ) ^ r))) →
    let Y := if x < 0 then reciprocal X else X
    let Z := squareIterate r Y
    0 < X.1 ∧ 0 < X.2 ∧ 0 ≤ Z.1 ∧ Z.Ordered ∧
      Z.Encloses (Real.exp ((x : ℝ) / (scale : ℝ)))
  /-- Source lines 78–81: lift a total sound point evaluator by the actual endpoint formula.
  No monotonicity of rounded outputs is assumed. Nonnegative lower endpoints pass through
  only under an explicit corresponding hypothesis on the point evaluator. -/
  endpoints : ∀ E : ℤ → ScaledInterval,
    (∀ j : ℤ, (E j).Ordered ∧ (E j).Encloses (Real.exp ((j : ℝ) / (scale : ℝ)))) →
    ∀ X : ScaledInterval, X.Ordered →
    let Y := if X.1 = X.2 then E X.1 else ((E X.1).1, (E X.2).2)
    Y.Ordered ∧ (∀ z : ℝ, X.Encloses z → Y.Encloses (Real.exp z)) ∧
      ((∀ j : ℤ, 0 ≤ (E j).1) → 0 ≤ Y.1)

/-- Correctness of exponential reconstruction and of the endpoint-lifting interface.

Source: `literature/source/verify_template.py`, lines 48–59 and 71–81, elaborating
the reciprocal/squaring and monotonicity method in the manuscript §4.1, lines 392–396.
DAG node: `R01_ExpReconstruction`.

Proof. Write S = 2^960 and s = (S : ℝ). Both S and s are strictly positive. For
the zero branch, the definition gives expAt(0) = (S,S), whose two real endpoints
are 1. Mathlib's `Real.exp_zero` gives exp(0) = 1, proving all zero conclusions.

For the cutoff branch, x ≤ -960*S implies x/s ≤ -960 and x < 0, so it is
disjoint from the preceding exact-zero branch. Since `Real.exp_one_gt_two` gives
exp(1) > 2, taking the positive integer power 960 gives
exp(960) = exp(1)^960 > 2^960 = s. Reciprocal order reversal on positive
numbers and `Real.exp_neg` yield exp(-960) = 1/exp(960) < 1/s.
Monotonicity and positivity of the real exponential then give
0 < exp(x/s) ≤ exp(-960) < 1/s. These are the bounds of `R01_ExpCutoff`.
The source's second branch returns (0,1), which is ordered and nonnegative and
whose real interpretation [0,1/s] contains exp(x/s). Equality at the cutoff is
allowed because the estimate exp(1) > 2 is strict. This branch returns immediately.

For general reconstruction, fix x ≠ 0, r and X = (L,U) as in the statement,
and let t = |x|/(s*2^r). The input inequalities S ≤ L ≤ U imply L > 0
and U > 0; these are exactly the two integer denominators in reciprocal X.
If x > 0, set w = t and retain Y = X, which is ordered and nonnegative and
encloses exp(w). If x < 0, set w = -t and Y = reciprocal X. Apply
`R01_IntervalReciprocal` to X: it gives an ordered nonnegative interval enclosing
1/exp(t). Mathlib's `Real.exp_neg` identifies this with exp(-t) = exp(w).
The lower endpoint may have rounded to zero, but no later reciprocal is taken.

Apply `R01_IteratedIntervalSquare` to Y and exp(w). To see the induction behind
that result, at zero steps Y encloses exp(w) = exp(w)^(2^0). At a successor
step the ordered nonnegative input interval permits `R01_IntervalSquare`, so the
next output encloses (exp(w)^(2^j))^2 = exp(w)^(2^(j+1)) and retains ordered
nonnegative endpoints. Thus after r steps the output encloses exp(w)^(2^r).
Mathlib's `Real.exp_nat_mul` rewrites this as exp(2^r*w). If x > 0 then
cast(natAbs x) = cast(x) and w = t; if x < 0 then cast(natAbs x) = -cast(x)
and w = -t. In either case, cancellation of the positive real factor 2^r gives
2^r*w = x/s. This proves the reconstruction enclosure and output invariants.
There is no restriction on r or upper bound on t in this argument. At r = 0
the result is Y itself, so there are no square operations.

For endpoint lifting, take E with the stated point-enclosure hypotheses and an
ordered input X = (l,u). If l = u, every enclosed z equals l/s; the output is
E(l), whose order and exponential enclosure are supplied by the hypothesis. If
l ≠ u and l/s ≤ z ≤ u/s, monotonicity gives
exp(l/s) ≤ exp(z) ≤ exp(u/s). The lower bound from E(l) and upper bound
from E(u) therefore enclose exp(z) in the chosen output Y. To prove output order
even without a z supplied by the caller, choose z = l/s, which is enclosed by X
because l ≤ u and s > 0. Its image enclosure shows Y.1/s ≤ Y.2/s, hence
Y.1 ≤ Y.2 after multiplying by s and reflecting integer casts. Both branches
have Y.1 = (E(l)).1, so a nonnegative-lower-endpoint premise on E passes through
directly. These are precisely the conclusions of `R01_ExpEndpointLift`.
No monotonicity of the rounded evaluator is needed, and positivity of exp(z)
alone is not used to infer a nonnegative lower interval endpoint.

Finally, the special branches return fixed pairs; the general reconstruction
performs at most one reciprocal followed by exactly r structurally recursive
squares. Endpoint lifting performs one or two calls to its total input function E.
All reconstruction work is finite. The Taylor loop's stopping bound and its
reduced enclosure remain the separate `R01_ReducedTaylorLoop` obligation.
Nothing here assumes correctness of the upstream `R01_IntervalExponentials` theorem
or successful evaluation of any particular root certificate. -/
theorem expReconstruction_correct : ExpReconstructionSpec := by
  have hs : 0 < scale := pow_pos (by decide : (0 : ℤ) < 2) bits
  have hsreal : 0 < (scale : ℝ) := Int.cast_pos.mpr hs
  refine ⟨?_, ?_, ?_, expEndpointLift_correct⟩
  · have hz : expAt 0 = (scale, scale) := by rw [expAt, ite_eq_left rfl]
    rw [hz]
    refine ⟨rfl, hs.le, le_rfl, ?_⟩
    simp only [ScaledInterval.Encloses, ScaledInterval.toSet, Set.mem_Icc,
      Real.exp_zero, div_self hsreal.ne', le_refl, and_self]
  · intro x hx
    have hcut : -(bits : ℤ) * scale < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (by decide : (0 : ℤ) < bits)) hs
    have hxzero : x ≠ 0 := (hx.trans_lt hcut).ne
    have heq : expAt x = (0, 1) := by rw [expAt, ite_eq_right hxzero, ite_eq_left hx]
    have hc := exp_cutoff x hx
    dsimp only
    rw [heq]
    exact ⟨rfl, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2.2⟩
  · intro x r X _ hscale hX hencl
    have hl : 0 < X.1 := hs.trans_le hscale
    have hu : 0 < X.2 := hl.trans_le hX
    let Y := if x < 0 then reciprocal X else X
    have hY : 0 ≤ Y.1 ∧ Y.Ordered ∧
        Y.Encloses (Real.exp ((x : ℝ) / ((scale : ℝ) * (2 : ℝ) ^ r))) := by
      by_cases hx : x < 0
      · have hrec := interval_reciprocal X hX hl
        have hvalue := (hrec.2.2.2.2.2 _ hencl).2
        have habs : (x.natAbs : ℝ) = -(x : ℝ) := by
          rw [Nat.cast_natAbs, abs_of_neg hx, Int.cast_neg]
        rw [habs, neg_div, Real.exp_neg, one_div, inv_inv] at hvalue
        simpa only [Y, ite_eq_left hx] using
          And.intro hrec.2.2.1 (And.intro hrec.2.2.2.2.1 hvalue)
      · have habs : (x.natAbs : ℝ) = (x : ℝ) := by
          rw [Nat.cast_natAbs, abs_of_nonneg (le_of_not_gt hx)]
        rw [habs] at hencl
        simpa only [Y, ite_eq_right hx] using And.intro hl.le (And.intro hX hencl)
    have hi := squareIterate_correct Y hY.2.1 hY.1 r
    have hvalue := hi.2.2.2 _ hY.2.2
    have hexp : Real.exp ((x : ℝ) / ((scale : ℝ) * (2 : ℝ) ^ r)) ^ (2 ^ r : ℕ) =
        Real.exp ((x : ℝ) / (scale : ℝ)) := by
      rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      field_simp
    rw [hexp] at hvalue
    exact ⟨hl, hu, hi.1, hi.2.2.1, hvalue⟩

end Hilbert16.Certificate.IntervalProgram
