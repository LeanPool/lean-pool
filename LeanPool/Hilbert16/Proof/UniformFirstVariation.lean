/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.C2CoordinateDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Uniform convergence to the first variation

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 379;
DAG node `C11_UniformFirstVariation`.

This scalar calculus statement supplies the compact C¹ limit used in terminal closure.
The source specializes it to `H (u, x) = P_u x` with `P_0 = id`. Joint C² regularity
on an open neighborhood of a closed parameter-space rectangle suffices. Both signs of
the parameter are allowed, and one threshold controls all points of the spatial interval.

Every derivative is an ordinary real derivative of an explicit coordinate slice.
The existence of open spatial neighborhoods is part of the conclusion, so endpoints
and singleton spatial intervals do not require a within-derivative convention.
The proof is the named stage-3 obligation recorded in the DAG.
-/

@[expose] public section

namespace Hilbert16

/-- Normalized parameter increments converge uniformly, together with their spatial
derivatives, to the first variation of a jointly C² function.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 379.
The source asserts the C¹ limit without proof; the following elementary calculus
argument is supplied by DAG node `C11_UniformFirstVariation`.

Write `I = [a,b]`, `K = [-r,r] × I`, `U(t,x) = ∂t H(t,x)`,
`X(t,x) = ∂x H(t,x)`, and `C(t,x) = ∂t X(t,x)`.

1. Joint C² regularity on the open set `Ω` gives C¹ functions `U` and `X` and a
   continuous function `C`. The bridge `C11_C2CoordinateDerivatives` identifies
   the ordinary coordinate derivatives by evaluating the Fréchet derivative on
   `(1,0)` and `(0,1)`. Symmetry of the second Fréchet derivative gives
   `∂x U = ∂t X`. Thus `A(x) = U(0,x)` is C¹ on the open slice
   `S_0 = {x | (0,x) ∈ Ω}`, which contains `I`, and `A'(x) = C(0,x)` there.

2. For `|u| < r`, the slices `S_u = {x | (u,x) ∈ Ω}` and `S_0` are open and
   contain `I`. On `S_u ∩ S_0`, the functions `H(u,·)` and `H(0,·)` are C².
   For nonzero `u`, subtracting them and dividing by the constant `u` gives
   `F_u` C¹ and `F_u'(x) = (X(u,x) - X(0,x))/u` on that open neighborhood.

3. Fix `ε > 0` and set `η = ε/2`. The rectangle `K` is compact as a product of
   compact real intervals. Heine-Cantor makes `U` and `C` uniformly continuous
   on `K`. Choose positive tolerances `d_U` and `d_C` for output accuracy `η`,
   using the metric characterization of uniform continuity, and put
   `δ = min r (min d_U d_C)`. Then `0 < δ ≤ r`. If `x ∈ I` and `|t| < δ`,
   both `(t,x)` and `(0,x)` belong to `K`, and their product-metric distance is
   `|t|`. Hence both `|U(t,x)-U(0,x)|` and `|C(t,x)-C(0,x)|` are less than `η`.
   The same `δ` works for every spatial point.

4. Fix `0 < u < δ` and `x ∈ I`. The scalar mean value theorem, applied to
   `t ↦ H(t,x)` on `[0,u]`, gives `t ∈ (0,u)` with `F_u(x) = U(t,x)`.
   The slice is continuous on the closed segment and has derivative `U` on
   its interior, by step 1. Since `|t| < δ`, step 3 bounds the value error by
   `η < ε`.

5. If `-δ < u < 0`, apply the same theorem on `[u,0]`. It gives
   `U(t,x) = (H(0,x)-H(u,x))/(0-u) = F_u(x)` for `u < t < 0`.
   Both signs cancel in the quotient, and `|t| < |u| < δ`. Thus the same
   value estimate holds. No quotient at parameter zero is used.

6. Apply the scalar mean value theorem to `t ↦ X(t,x)` on the same ordered
   parameter segment. This function is continuous and has derivative `C`.
   In either sign case there is an intermediate `s`, with `|s| < δ`, such
   that `(X(u,x)-X(0,x))/u = C(s,x)`. Steps 1 and 2 identify the derivative
   error with `C(s,x)-C(0,x)`, which step 3 bounds by `η < ε`. The two
   intermediate points may depend on `x`; the chosen `δ` does not.

7. Assemble the two estimates for every `x ∈ I` and every `0 < |u| < δ`.
   They express uniform convergence of the functions and their derivatives.
   The `η = ε/2` margin also gives strictly small suprema; using `η = ε/4`
   instead controls the sum of the two supremum errors. The construction of
   open neighborhoods handles `a = b` as well. Restricting to `u > 0` gives
   the one-sided limit used in the source. No quantitative rate is asserted.
-/
theorem uniform_first_variation (H : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (a b r : ℝ) (_hab : a ≤ b) (hr : 0 < r) (hΩ : IsOpen Ω)
    (hbox : Set.prod (Set.Icc (-r) r) (Set.Icc a b) ⊆ Ω)
    (hH : ContDiffOn ℝ 2 H Ω) :
    let A : ℝ → ℝ := fun x ↦ deriv (fun t ↦ H (t, x)) 0
    let F : ℝ → ℝ → ℝ := fun u x ↦ (H (u, x) - H (0, x)) / u
    (∃ V : Set ℝ, IsOpen V ∧ Set.Icc a b ⊆ V ∧ ContDiffOn ℝ 1 A V ∧
      ∀ x ∈ V, deriv A x = deriv (fun t ↦ deriv (fun y ↦ H (t, y)) x) 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      ∀ u : ℝ, 0 < |u| → |u| < δ →
        (∃ V : Set ℝ, IsOpen V ∧ Set.Icc a b ⊆ V ∧ ContDiffOn ℝ 1 (F u) V) ∧
        ∀ x ∈ Set.Icc a b,
          |F u x - A x| < ε ∧ |deriv (F u) x - deriv A x| < ε) := by
  -- The estimates do not need nonemptiness, but the original hypothesis is retained.
  dsimp only
  let U : ℝ × ℝ → ℝ := fun z ↦ deriv (fun t ↦ H (t, z.2)) z.1
  let X : ℝ × ℝ → ℝ := fun z ↦ deriv (fun y ↦ H (z.1, y)) z.2
  let C : ℝ × ℝ → ℝ := fun z ↦ deriv (fun t ↦ X (t, z.2)) z.1
  obtain ⟨hU, hX, hC, hspace, hparam⟩ := c2_coordinate_derivatives H Ω hΩ hH
  change ContDiffOn ℝ 1 U Ω at hU
  change ContDiffOn ℝ 1 X Ω at hX
  change ContinuousOn C Ω at hC
  have hmem (t x : ℝ) (ht : |t| ≤ r) (hx : x ∈ Set.Icc a b) : (t, x) ∈ Ω :=
    hbox ⟨abs_le.mp ht, hx⟩
  have hzero (x : ℝ) (hx : x ∈ Set.Icc a b) : (0, x) ∈ Ω :=
    hmem 0 x (by simpa using hr.le) hx
  have hA (x : ℝ) (hx : (0, x) ∈ Ω) :
      deriv (fun y ↦ U (0, y)) x = C (0, x) :=
    ((hspace 0).2.2.2 x hx).2.deriv
  constructor
  · refine ⟨{x | (0, x) ∈ Ω}, (hspace 0).1, hzero, (hspace 0).2.2.1, ?_⟩
    exact hA
  · intro ε hε
    let K := Set.prod (Set.Icc (-r) r) (Set.Icc a b)
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨dU, hdU, hdistU⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous (hU.continuousOn.mono hbox)) ε hε
    obtain ⟨dC, hdC, hdistC⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous (hC.mono hbox)) ε hε
    let δ := min r (min dU dC)
    have hδ : 0 < δ := lt_min hr (lt_min hdU hdC)
    have hδr : δ ≤ r := min_le_left _ _
    have hδU : δ ≤ dU := (min_le_right _ _).trans (min_le_left _ _)
    have hδC : δ ≤ dC := (min_le_right _ _).trans (min_le_right _ _)
    have herr (t x : ℝ) (ht : |t| < δ) (hx : x ∈ Set.Icc a b) :
        |U (t, x) - U (0, x)| < ε ∧ |C (t, x) - C (0, x)| < ε := by
      have htk : (t, x) ∈ K := ⟨abs_le.mp (ht.le.trans hδr), hx⟩
      have h0k : (0, x) ∈ K := ⟨by constructor <;> linarith, hx⟩
      constructor
      · simpa only [Real.dist_eq] using
          hdistU (t, x) htk (0, x) h0k (by
            simpa only [dist_prod_same_right, Real.dist_eq, sub_zero] using ht.trans_le hδU)
      · simpa only [Real.dist_eq] using
          hdistC (t, x) htk (0, x) h0k (by
            simpa only [dist_prod_same_right, Real.dist_eq, sub_zero] using ht.trans_le hδC)
    refine ⟨δ, hδ, hδr, ?_⟩
    intro u hu huδ
    have hune : u ≠ 0 := abs_pos.mp hu
    have hur : |u| ≤ r := huδ.le.trans hδr
    have hfu (x : ℝ) (hx : x ∈ Set.Icc a b) :
        HasDerivAt (fun y ↦ (H (u, y) - H (0, y)) / u)
          ((X (u, x) - X (0, x)) / u) x :=
      (((hspace u).2.2.2 x (hmem u x hur hx)).1.sub
        ((hspace 0).2.2.2 x (hzero x hx)).1).div_const u
    constructor
    · refine ⟨{x | (u, x) ∈ Ω} ∩ {x | (0, x) ∈ Ω},
        (hspace u).1.inter (hspace 0).1, ?_, ?_⟩
      · intro x hx
        exact ⟨hmem u x hur hx, hzero x hx⟩
      · exact (((hspace u).2.1.of_le (by norm_num)).mono Set.inter_subset_left |>.sub
          (((hspace 0).2.1.of_le (by norm_num)).mono Set.inter_subset_right)).div_const u
    · intro x hx
      -- Parametrize the segment from 0 to u by t ↦ t*u, with 0 ≤ t ≤ 1.
      -- This is the ordered-interval mean value argument for either sign of u.
      have hscale (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |t * u| < δ := by
        calc
          |t * u| = t * |u| := by rw [abs_mul, abs_of_nonneg ht.1]
          _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg u)
          _ = |u| := one_mul _
          _ < δ := huδ
      have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t * u, x) ∈ Ω :=
        hmem (t * u) x ((hscale t ht).le.trans hδr) hx
      have hdH (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
          HasDerivAt (fun s ↦ H (s * u, x)) (U (t * u, x) * u) t := by
        convert! (((hparam x).2 (t * u) (hseg t ht)).1.comp t
          ((hasDerivAt_id t).mul_const u)) using 1
        simp [U]
      have hdX (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
          HasDerivAt (fun s ↦ X (s * u, x)) (C (t * u, x) * u) t := by
        convert! (((hparam x).2 (t * u) (hseg t ht)).2.comp t
          ((hasDerivAt_id t).mul_const u)) using 1
        simp [C, X]
      obtain ⟨t, ht, heqt⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ H (s * u, x)) (fun s ↦ U (s * u, x) * u) zero_lt_one
        (fun s hs ↦ (hdH s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hdH s ⟨hs.1.le, hs.2.le⟩)
      obtain ⟨s, hs, heqs⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ X (t * u, x)) (fun t ↦ C (t * u, x) * u) zero_lt_one
        (fun t ht ↦ (hdX t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hdX t ⟨ht.1.le, ht.2.le⟩)
      have heqv : (H (u, x) - H (0, x)) / u = U (t * u, x) := by
        symm
        apply (eq_div_iff hune).mpr
        simpa using heqt
      have heqd : (X (u, x) - X (0, x)) / u = C (s * u, x) := by
        symm
        apply (eq_div_iff hune).mpr
        simpa using heqs
      constructor
      · change |(H (u, x) - H (0, x)) / u - U (0, x)| < ε
        rw [heqv]
        exact (herr (t * u) x (hscale t ⟨ht.1.le, ht.2.le⟩) hx).1
      · rw [(hfu x hx).deriv]
        change |(X (u, x) - X (0, x)) / u - deriv (fun y ↦ U (0, y)) x| < ε
        rw [hA x (hzero x hx), heqd]
        exact (herr (s * u) x (hscale s ⟨hs.1.le, hs.2.le⟩) hx).2

end Hilbert16
