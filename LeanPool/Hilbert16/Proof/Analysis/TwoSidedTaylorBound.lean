/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-sided scalar Taylor estimates with a prescribed coefficient

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, line 315,
and §3.3, line 350. DAG node: `C07_TwoSidedTaylorBound`.

The manuscript invokes first-order parameter expansions with quadratic remainders.
This generic scalar estimate is the quantitative ingredient used by the uniform
parameter Taylor lemma and by the normalized regular-section Taylor lemma.
Its coefficient is the given bound on the ordinary second derivative, so callers can
choose one coefficient before fixing their parameter or spatial point.
-/

@[expose] public section

namespace Hilbert16

open Set

/-- A second-derivative bound controls the derivative increment and first-order remainder.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, line 315,
and §3.3, line 350. DAG node: `C07_TwoSidedTaylorBound`.
The following proof expands the scalar Taylor argument omitted by the manuscript.

All derivatives are ordinary ambient derivatives on the open neighborhood `J`.
The interval is closed, the radius and bound may be zero, and both signs of the input
are included. No sign assumption on `f` or its first derivative is required, and `J`
need not be connected. The coefficient `A` is supplied, rather than existentially
chosen, and the quadratic coefficient is deliberately not the sharp `A / 2`.

Proof, following the eight steps of the DAG:

1. Put `g = deriv f` and `q = deriv g`. Lower the given smoothness order to obtain
   that `f` is C¹ on `J`. By `ContDiffOn.deriv_of_isOpen`, `g` is C¹ on `J` too.
   `ContDiffOn.continuousOn` gives continuity of both functions there. At each `x ∈ J`,
   openness gives `J ∈ 𝓝 x`; `ContDiffOn.contDiffAt` followed by
   `ContDiffAt.differentiableAt_one` gives ordinary differentiability of `f` and `g`.
   `DifferentiableAt.hasDerivAt` therefore supplies their actual derivatives `g x`
   and `q x`. These are the four regularity leaves recorded in the DAG.

2. Since `s ≥ 0`, zero belongs to `[-s,s]`. Whenever `|t| ≤ s`, the whole ordered
   segment from zero to `t` is contained in `[-s,s] ⊆ J`. On that segment, every `c`
   satisfies `|c| ≤ |t| ≤ s`. Restrict the preceding continuity to the closed segment
   and its ordinary derivative witnesses to the open interior. The mean value theorem
   consequently applies whenever `t ≠ 0`, including at either endpoint `t = ±s`.

3. For `0 < t` with `|t| ≤ s`, apply `exists_hasDerivAt_eq_slope` to `g` with
   derivative `q` on `[0,t]`. For some `c ∈ (0,t)`,
   `q c = (g t - g 0) / t`, hence `g t - g 0 = t * q c`.
   The hypothesis bounds `|q c|` by `A`, giving `|g t - g 0| ≤ A * |t|`.

4. For `t < 0`, apply the same theorem on `[t,0]` instead. Now
   `q c = (g 0 - g t) / (-t)`. Multiplying and negating gives the same identity
   `g t - g 0 = t * q c`, so the same bound follows. At `t = 0` both sides vanish.
   Thus the derivative-increment estimate holds for every `|t| ≤ s`.

5. Put `e t = f t - f 0 - t * g 0`. Continuity of sums and products gives continuity
   on `J`. The sum and product derivative rules, with the derivatives of constants
   and the identity, give `HasDerivAt e (g t - g 0) t` at every `t ∈ J`.
   Subtraction can be written using addition and multiplication by `-1`. Also `e 0 = 0`.

6. For nonzero `η` with `|η| ≤ s`, apply `exists_hasDerivAt_eq_slope` to `e`,
   with derivative `t ↦ g t - g 0`, on the ordered segment between zero and `η`.
   If `η > 0`, its slope is `(e η - e 0) / η`. If `η < 0`, its slope is
   `(e 0 - e η) / (-η)`. In either case multiplication and `e 0 = 0` give
   `e η = η * (g c - g 0)` for an intermediate `c` with `|c| ≤ |η| ≤ s`.

7. Apply step 4's derivative-increment bound at this `c`. Taking absolute values gives
   `|e η| ≤ |η| * A * |c| ≤ |η| * A * |η| = A * η²`.
   The second inequality uses `A ≥ 0`, and the last equality uses `|η|² = η²`.
   At `η = 0`, the same conclusion follows directly from `e 0 = 0`.

8. Combine the derivative estimate with the remainder estimate. If `s = 0`, only
   `η = 0` is allowed; if `A = 0`, both differences vanish by the same inequalities.
   No new constant, shrinkage of the interval, or division by zero has been introduced.
   Every segment used lies in `[-s,s]`, even if `J` is disconnected. Its endpoints
   are interior points of `J`, so all derivative expressions have their ambient meaning.
-/
theorem two_sided_taylor_bound
    (f : ℝ → ℝ) (J : Set ℝ) (s A : ℝ)
    (hJ : IsOpen J) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ 2 f J) (hsub : Icc (-s) s ⊆ J)
    (hbound : ∀ t ∈ Icc (-s) s, |deriv (deriv f) t| ≤ A) :
    ∀ η : ℝ, |η| ≤ s →
      |deriv f η - deriv f 0| ≤ A * |η| ∧
        |f η - f 0 - η * deriv f 0| ≤ A * η ^ 2 := by
  have hf1 : ContDiffOn ℝ 1 f J := hf.of_le (by decide)
  have hg1 : ContDiffOn ℝ 1 (deriv f) J := hf.deriv_of_isOpen hJ (by decide)
  have hdf : ∀ t ∈ J, HasDerivAt f (deriv f t) t := fun t ht ↦
    (hf1.contDiffAt (hJ.mem_nhds ht)).differentiableAt_one.hasDerivAt
  have hdg : ∀ t ∈ J, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht ↦
    (hg1.contDiffAt (hJ.mem_nhds ht)).differentiableAt_one.hasDerivAt
  have hzero : (0 : ℝ) ∈ Icc (-s) s := ⟨neg_nonpos.mpr hs, hs⟩
  -- The convex mean value inequality handles both signs and the zero input together.
  have hinc : ∀ t : ℝ, |t| ≤ s → |deriv f t - deriv f 0| ≤ A * |t| := by
    intro t ht
    have h := (convex_Icc (-s) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hdg x (hsub hx)).hasDerivWithinAt)
      (fun x hx ↦ show ‖deriv (deriv f) x‖ ≤ A by
        simpa only [Real.norm_eq_abs] using hbound x hx)
      hzero (abs_le.mp ht)
    simpa only [Real.norm_eq_abs, sub_zero] using h
  intro η hη
  refine ⟨hinc η hη, ?_⟩
  -- On this smaller interval the affine-corrected derivative is bounded by A * |η|.
  have hsmall : Icc (-|η|) |η| ⊆ Icc (-s) s := by
    intro t ht
    exact abs_le.mp ((abs_le.mpr ht).trans hη)
  have herr : ∀ t ∈ Icc (-|η|) |η|,
      HasDerivWithinAt (fun x ↦ f x - f 0 - x * deriv f 0)
        (deriv f t - deriv f 0) (Icc (-|η|) |η|) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    simpa only [one_mul, id_eq] using
      ((hdf t (hsub (hsmall ht))).sub_const (f 0)).fun_sub
        ((hasDerivAt_id t).mul_const (deriv f 0))
  have hrem := (convex_Icc (-|η|) |η|).norm_image_sub_le_of_norm_hasDerivWithin_le
    herr (fun t ht ↦ show ‖deriv f t - deriv f 0‖ ≤ A * |η| by
      rw [Real.norm_eq_abs]
      exact (hinc t ((abs_le.mpr ht).trans hη)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hA))
    (show (0 : ℝ) ∈ Icc (-|η|) |η| from
      ⟨neg_nonpos.mpr (abs_nonneg η), abs_nonneg η⟩)
    (show η ∈ Icc (-|η|) |η| from abs_le.mp le_rfl)
  calc
    |f η - f 0 - η * deriv f 0| ≤ (A * |η|) * |η| := by
      simpa only [Real.norm_eq_abs, zero_mul, sub_self, sub_zero] using hrem
    _ = A * η ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end Hilbert16
