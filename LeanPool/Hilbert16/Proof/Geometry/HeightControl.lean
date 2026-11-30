/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import LeanPool.Hilbert16.Proof.Geometry.ProductEnvelope
public import LeanPool.Hilbert16.Proof.Geometry.SmallPerturbation
public import LeanPool.Hilbert16.Proof.Geometry.SmoothIntervalInverse
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Height control for the Chebyshev host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 170–183,
especially the definition of the perturbation and Lemma `lem:geom` (1).
DAG node: `G01H_HeightControl`.

The theorem uses the exact data from `Paper.Geometry.ChebyshevData`, including the supremum
defining `M`. The sharper bound `H(c₀) < 1/4` follows from the source constants and is used by
the bottom-corner construction. The inverse on the full closed height interval is smooth
in the sense of local extensions to open real intervals, including at both endpoints.

The proof is a stage-2 obligation. Its three existing proof dependencies are
`G01H_ProductEnvelope`, `G01H_SmallPerturbation`, and `G01H_SmoothIntervalInverse`.
They have no Lean declarations yet and will be imported when this theorem is proved.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16.ChebyshevData

/-- The exact height estimates and smooth interval inverse for the source host.

Source: §2.1, lines 170–183, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
the expanded proof is DAG node `G01H_HeightControl`.

Proof: Put `n = 2s` and `d = 40s + 20`. For `i : Fin n`, the source index is `i.val + 1`.
The positive denominator gives `0 < (i.val + 1)/d ≤ 2s/d < 1/20`, and differences of
levels have the sign of the index difference. Thus the levels are rational, strictly
increasing, and lie in `(9/10, 19/20)`. There are an even number `n ≥ 4` of them.

Apply `G01H_ProductEnvelope` to these roots. To see its endpoint estimate directly,
for `|y| ≤ 2` and each positive root `c`, one has `|y-c| ≤ 2+c = |-2-c|`.
Expand the first derivative as the sum of products omitting one factor and the second
as the sum of products omitting two ordered distinct factors. The triangle inequality
bounds each derivative's absolute value by its value in absolute value at `-2`.
At `-2` the three polynomial values have signs positive, negative, positive, respectively.
Consequently their sum of absolute values is `R(-2)-R₁(-2)+R₂(-2)`. This bounds the
control integrand everywhere on `[-2,2]` and is attained at `-2`. The image is nonempty
and bounded above, so its real supremum `M` equals that nonnegative endpoint value.
Products, sums and derivatives of these rational-root polynomials give rational values
at rational points; hence `M` is the image of a rational number.

It follows that `epsilon = delta/(1+M)` is positive and rational. Each of the three
absolute values on the compact interval is at most `M`; multiplying gives at most
`delta*M/(1+M) < delta`. At `bottomLevel = 1/4`, every factor of `R` is negative and
their number is even, so `R(bottomLevel)>0`; at `1` every factor is positive.
At a root, every term in the derivative sum except the one omitting that root vanishes,
giving the displayed product over the other indices. Distinct levels make it nonzero.
For `|y|>2`, every summand in `R₂(y)` is a product of the positive even number `2s-2`
of factors of the same sign. Each summand is positive, and there is at least one.

The polynomial `X² + epsilon*R` evaluates to `H`, so `H` is smooth and its two analytic
derivatives are `2y + epsilon*R₁(y)` and `2 + epsilon*R₂(y)`. On `[-2,2]` the latter
exceeds `2-delta>1`, and outside it exceeds `2`. Hence `H'` is strictly increasing.
At `bottomLevel`, `H' > 1/2-delta>0`, so `H'>0` and `H` is strictly increasing on
`[bottomLevel,∞)`. The positive perturbation at `bottomLevel` gives the lower bound
`bottomLevel² < H(bottomLevel)`, and the compact estimates give
`H(bottomLevel) < 1/16+delta < 1/4`,
`H(89/100) > (89/100)²-delta > 3/4`, and
`H(97/100) < (97/100)²+delta < 1`.
Strict monotonicity compares these last two heights; `R(1)>0` gives `H(1)>1`.
These are precisely the estimates packaged by `G01H_SmallPerturbation`.

Finally apply `G01H_SmoothIntervalInverse` to `X² + epsilon*R` on `[bottomLevel,1]`.
Continuity and strict monotonicity give a bijection onto the closed interval between
the endpoint values by the intermediate value theorem. Compactness gives the inverse
continuity, so this is a homeomorphism `e`; both `e` and its inverse are strictly
increasing. At every point of the domain, including the endpoints, the derivative is
nonzero. The smooth inverse function theorem on an open neighborhood therefore gives
a smooth inverse `g` on a smaller open real interval about the corresponding height.
Continuity of the closed-interval inverse allows that interval to be shrunk until
the inverse stays in the local source neighborhood. Uniqueness there makes `g` agree
with `e.symm` on the intersection, while `H(g(v))=v` on the whole open interval.
This proves the stated endpoint extensions as well as both inverse identities. -/
theorem heightControl (s : ℕ) (hs : 2 ≤ s) :
    M s = (R s).eval (-2) - (R1 s).eval (-2) + (R2 s).eval (-2) ∧
    0 ≤ M s ∧
    (∃ m : ℚ, (m : ℝ) = M s) ∧
    0 < epsilon s ∧
    (∃ e : ℚ, (e : ℝ) = epsilon s) ∧
    (∀ y ∈ Set.Icc (-2 : ℝ) 2,
      epsilon s * |(R s).eval y| < delta ∧
      epsilon s * |(R1 s).eval y| < delta ∧
      epsilon s * |(R2 s).eval y| < delta) ∧
    (∀ i : Fin (2 * s), (9 / 10 : ℝ) < level s i ∧ level s i < 19 / 20) ∧
    StrictMono (level s) ∧
    0 < (R s).eval bottomLevel ∧
    0 < (R s).eval 1 ∧
    (∀ i : Fin (2 * s),
      (R1 s).eval (level s i) =
        ∏ j ∈ Finset.univ.erase i, (level s i - level s j)) ∧
    (∀ i : Fin (2 * s), (R1 s).eval (level s i) ≠ 0) ∧
    ContDiff ℝ ∞ (H s) ∧
    (∀ y : ℝ, deriv (H s) y = 2 * y + epsilon s * (R1 s).eval y) ∧
    (∀ y : ℝ, deriv (deriv (H s)) y = 2 + epsilon s * (R2 s).eval y) ∧
    (∀ y : ℝ, 1 < deriv (deriv (H s)) y) ∧
    (∀ y ∈ Set.Ici bottomLevel, 0 < deriv (H s) y) ∧
    StrictMonoOn (H s) (Set.Ici bottomLevel) ∧
    bottomLevel ^ 2 < H s bottomLevel ∧
    H s bottomLevel < 1 / 4 ∧
    (3 / 4 : ℝ) < H s (89 / 100) ∧
    H s (89 / 100) < H s (97 / 100) ∧
    H s (97 / 100) < 1 ∧
    1 < H s 1 ∧
    ∃ e : Set.Icc bottomLevel (1 : ℝ) ≃ₜ Set.Icc (H s bottomLevel) (H s 1),
      (∀ x : Set.Icc bottomLevel (1 : ℝ), (e x : ℝ) = H s x) ∧
      StrictMono e ∧ StrictMono e.symm ∧
      (∀ u : Set.Icc (H s bottomLevel) (H s 1), H s (e.symm u) = (u : ℝ)) ∧
      (∀ u : Set.Icc (H s bottomLevel) (H s 1),
        ∃ a b : ℝ, (u : ℝ) ∈ Set.Ioo a b ∧
          ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Set.Ioo a b) ∧
            (∀ v : Set.Icc (H s bottomLevel) (H s 1),
              (v : ℝ) ∈ Set.Ioo a b → g v = (e.symm v : ℝ)) ∧
            (∀ v ∈ Set.Ioo a b, H s (g v) = v)) := by
  classical
  have hd : 0 < 40 * (s : ℝ) + 20 := by positivity
  have hlevels (i : Fin (2 * s)) :
      (9 / 10 : ℝ) < level s i ∧ level s i < 19 / 20 := by
    have hi : (i.val : ℝ) + 1 ≤ 2 * (s : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hfrac : ((i.val : ℝ) + 1) / (40 * (s : ℝ) + 20) < 1 / 20 := by
      apply (div_lt_iff₀ hd).mpr
      linarith
    have hfracpos : 0 < ((i.val : ℝ) + 1) / (40 * (s : ℝ) + 20) := by positivity
    dsimp only [level]
    constructor <;> linarith
  have hmono : StrictMono (level s) := by
    intro i j hij
    dsimp only [level]
    apply add_lt_add_right
    apply (div_lt_div_iff_of_pos_right hd).mpr
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  have hratlevels (i : Fin (2 * s)) : ∃ r : ℚ, (r : ℝ) = level s i := by
    refine ⟨9 / 10 + ((i.val : ℚ) + 1) / (40 * (s : ℚ) + 20), ?_⟩
    push_cast
    rfl
  have heven : Even (Fintype.card (Fin (2 * s))) := by
    simpa only [Fintype.card_fin] using even_two_mul s
  have hcard : 2 ≤ Fintype.card (Fin (2 * s)) := by
    simp only [Fintype.card_fin]
    omega
  have hroots (i : Fin (2 * s)) : 0 < level s i ∧ level s i < 1 := by
    constructor <;> linarith [(hlevels i).1, (hlevels i).2]
  obtain ⟨_, _, _, _, hEn, hF, hsup, hrat, hout, hsimple⟩ :=
    Hilbert16.productEnvelope (level s) heven hcard hroots
  have hM : M s = (R s).eval (-2) - (R1 s).eval (-2) + (R2 s).eval (-2) := hsup
  have hMn : 0 ≤ M s := by rw [hM]; exact hEn
  have hMr : ∃ m : ℚ, (m : ℝ) = M s := by
    obtain ⟨m, hm⟩ := hrat hratlevels
    exact ⟨m, hm.trans hM.symm⟩
  have hden : 0 < 1 + M s := by linarith
  have hdelta : 0 < delta := by norm_num [delta]
  have heps : 0 < epsilon s := div_pos hdelta hden
  have hepsrat : ∃ e : ℚ, (e : ℝ) = epsilon s := by
    obtain ⟨m, hm⟩ := hMr
    refine ⟨(1 / 1000000 : ℚ) / (1 + m), ?_⟩
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, hm, epsilon, delta]
  have hscale (z : ℝ) (hz : z ≤ M s) : epsilon s * z < delta := by
    have hcancel : epsilon s * (1 + M s) = delta := div_mul_cancel₀ _ hden.ne'
    calc
      epsilon s * z ≤ epsilon s * M s := mul_le_mul_of_nonneg_left hz heps.le
      _ < delta := by nlinarith
  have hsmall (y : ℝ) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
      epsilon s * |(R s).eval y| < delta ∧
      epsilon s * |(R1 s).eval y| < delta ∧
      epsilon s * |(R2 s).eval y| < delta := by
    have hb : |(R s).eval y| + |(R1 s).eval y| + |(R2 s).eval y| ≤ M s := by
      rw [hM]
      exact hF y hy
    have h0 := abs_nonneg ((R s).eval y)
    have h1 := abs_nonneg ((R1 s).eval y)
    have h2 := abs_nonneg ((R2 s).eval y)
    exact ⟨hscale _ (by linarith), hscale _ (by linarith), hscale _ (by linarith)⟩
  have hbottom : 0 < (R s).eval bottomLevel := by
    have heq : (R s).eval bottomLevel =
        ∏ i : Fin (2 * s), (level s i - bottomLevel) := by
      simp only [R, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      calc
        ∏ i : Fin (2 * s), (bottomLevel - level s i) =
            ∏ i : Fin (2 * s), -(level s i - bottomLevel) := by
          apply Finset.prod_congr rfl
          intro i _
          ring
        _ = ∏ i : Fin (2 * s), (level s i - bottomLevel) := by
          rw [Finset.prod_neg]
          simp only [Finset.card_univ, heven.neg_one_pow, one_mul]
    rw [heq]
    apply Finset.prod_pos
    intro i _
    have hi := (hlevels i).1
    dsimp only [bottomLevel]
    linarith
  have hone : 0 < (R s).eval 1 := by
    simp only [R, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_pos
    intro i _
    linarith [(hlevels i).2]
  have hsimple' := hsimple hmono.injective
  obtain ⟨hsmooth, hderiv, hderiv2, hsecond, _, _, _, _, hpositive, hmonotone,
    hlower, hquarter, h89, h8997, h97, hheightone⟩ :=
    Hilbert16.smallPerturbation (R s) (epsilon s) heps hsmall hbottom hone
      (fun y hy ↦ (hout y hy).le)
  refine ⟨hM, hMn, hMr, heps, hepsrat, hsmall, hlevels, hmono, hbottom, hone,
    (fun i ↦ (hsimple' i).1), (fun i ↦ (hsimple' i).2), hsmooth, hderiv, hderiv2,
    hsecond, hpositive, hmonotone, hlower, hquarter, h89, h8997, h97, hheightone, ?_⟩
  let Q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C (epsilon s) * R s
  have hQ : H s = fun y : ℝ ↦ Q.eval y := by
    funext y
    simp [H, Q]
  have hQderiv (y : ℝ) (hy : y ∈ Set.Icc bottomLevel 1) :
      0 < Q.derivative.eval y := by
    rw [← Q.deriv, ← hQ]
    exact hpositive y hy.1
  rw [hQ]
  exact Hilbert16.smoothIntervalInverse Q bottomLevel 1 (by norm_num [bottomLevel]) hQderiv

end Hilbert16.ChebyshevData
