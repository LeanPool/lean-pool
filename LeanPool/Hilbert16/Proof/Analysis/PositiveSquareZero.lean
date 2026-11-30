/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A squared simple zero with positive weight

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 224–227,
especially the assertion of nondegenerate quadratic zeros at line 227.
DAG node: `G04Q_PositiveSquareZero`.

This supplies the local calculus used by `G04_EdgeSamples`. All derivatives are ordinary
derivatives on open neighborhoods. The quadratic coefficient is explicit, and its change
under a regular coordinate is the square of the coordinate derivative. No hypothesis is
made about the functions away from their given neighborhoods.
-/

@[expose] public section

namespace Hilbert16

open Set Filter
open scoped Topology ContDiff

/-- A squared simple zero times a positive C² weight has a nondegenerate quadratic zero,
with the same property in every regular C² coordinate.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 227.
DAG node: `G04Q_PositiveSquareZero`. This is the elementary calculation omitted in the source.

The first conjunction gives the conclusions for `z(t) = g(t)² * h(t)` at `a` with
`c = g'(a)² * h(a)`. Its single radius gives both bounds and the unique zero. The second
conjunction gives every conclusion for `z ∘ φ` with coefficient `c * φ'(u₀)²`. It requires
only local C² regularity of `φ`, its value at `u₀`, and a nonzero derivative there; the
conclusion shrinks the interval into both its domain and the preimage of `U`.

Proof to be formalized in stage 3:

1. Since `U` is open, C² regularity supplies ambient first derivatives throughout `U`.
   By `C08_ContDiffDerivative`, `g'` and `h'` are C¹ there, so their derivatives also
   exist. In particular `g` and `h` are continuous at `a`. The assumptions give
   `c = g'(a)² * h(a) > 0`, since the square of a nonzero real number is positive.

2. Apply `C08_DerivativeProduct` twice to `(g * g) * h`. At every point of `U`,
   `z' = 2*g*g'*h + g²*h'`. Substituting `g(a)=0` gives `z(a)=z'(a)=0`.

3. Differentiate the displayed expression using `C08_DerivativeProduct` and
   `C08_DerivativeAddition`. Its derivative on `U` is
   `2*(g')²*h + 2*g*g''*h + 4*g*g'*h' + g²*h''`.
   At `a` this reduces to `2*c`. The expression for `z'` agrees with the actual
   derivative function on a neighborhood of `a`, so their derivatives at `a` agree:
   their difference quotients agree for every sufficiently small nonzero increment.
   Thus `z''(a)=2*c>0`; no equality outside `U` is needed.

4. By `M_G04Q_DerivativeSlope`, `(g(t)-g(a))/(t-a)` tends to `g'(a)` on the full
   punctured neighborhood. Since `g(a)=0` and `h(t)` tends to `h(a)`, taking the square
   and multiplying gives `z(t)/(t-a)² → c`. The quotient identity is field algebra
   for `t≠a`; no assertion is made about its limit on the unpunctured neighborhood.

5. The punctured limit with error `c/2>0` gives `δ>0` such that
   `c/2 < z(t)/(t-a)² < 3*c/2` when `0<|t-a|<δ`. Choose also `r>0` with
   `(a-r,a+r)⊆U`, and take `η=min(δ,r)>0`. For nonzero `t-a`, multiply by the
   positive square and weaken `3*c/2` to `2*c`. For `t=a` both bounds are equalities.

6. If `|t-a|<η` and `t≠a`, the lower bound is strictly positive, hence `z(t)>0`.
   Together with `z(a)=0`, this gives the zero-set equivalence on the same interval.

7. For a permitted `φ`, continuity at `u₀` gives an open interval `W` about `u₀`
   contained in `V` with `φ(W)⊆U`. By `M_C11_ContDiffComposition`, `G=g∘φ` and
   `H=h∘φ` are C² on `W`. Their values are `G(u₀)=0` and `H(u₀)=h(a)>0`.
   By `C08_ScalarChainRule`, `G'(u₀)=g'(a)*φ'(u₀)≠0`.

8. Repeat steps 1–6 for `G,H,u₀,W`. Their square product is `z∘φ` and the
   coefficient is `(g'(a)*φ'(u₀))²*h(a)=c*φ'(u₀)²>0`. The resulting radius lies
   inside `W`, hence inside `V ∩ φ⁻¹(U)`, and gives all stated conclusions. A negative
   `φ'(u₀)` is allowed; a zero derivative would permit a higher order of vanishing.
-/
theorem positiveSquareZero
    (g h : ℝ → ℝ) (a : ℝ) (U : Set ℝ) (hU : IsOpen U) (ha : a ∈ U)
    (hg : ContDiffOn ℝ 2 g U) (hh : ContDiffOn ℝ 2 h U)
    (hg_zero : g a = 0) (hg_deriv : deriv g a ≠ 0) (hh_pos : 0 < h a) :
    let z : ℝ → ℝ := fun t ↦ (g t) ^ 2 * h t
    let c : ℝ := (deriv g a) ^ 2 * h a
    (0 < c ∧ z a = 0 ∧ deriv z a = 0 ∧ deriv (deriv z) a = 2 * c ∧
      0 < deriv (deriv z) a ∧
      Tendsto (fun t ↦ z t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 c) ∧
      ∃ η : ℝ, 0 < η ∧ Ioo (a - η) (a + η) ⊆ U ∧
        ∀ t : ℝ, |t - a| < η →
          c / 2 * (t - a) ^ 2 ≤ z t ∧ z t ≤ 2 * c * (t - a) ^ 2 ∧
          (z t = 0 ↔ t = a)) ∧
    ∀ (φ : ℝ → ℝ) (u₀ : ℝ) (V : Set ℝ),
      IsOpen V → u₀ ∈ V → ContDiffOn ℝ 2 φ V → φ u₀ = a → deriv φ u₀ ≠ 0 →
      let w : ℝ → ℝ := z ∘ φ
      let d : ℝ := c * (deriv φ u₀) ^ 2
      0 < d ∧ w u₀ = 0 ∧ deriv w u₀ = 0 ∧ deriv (deriv w) u₀ = 2 * d ∧
        0 < deriv (deriv w) u₀ ∧
        Tendsto (fun u ↦ w u / (u - u₀) ^ 2) (𝓝[≠] u₀) (𝓝 d) ∧
        ∃ η : ℝ, 0 < η ∧ Ioo (u₀ - η) (u₀ + η) ⊆ V ∩ φ ⁻¹' U ∧
          ∀ u : ℝ, |u - u₀| < η →
            d / 2 * (u - u₀) ^ 2 ≤ w u ∧ w u ≤ 2 * d * (u - u₀) ^ 2 ∧
            (w u = 0 ↔ u = u₀) := by
  have base
    (g h : ℝ → ℝ) (a : ℝ) (U : Set ℝ) (hU : IsOpen U) (ha : a ∈ U)
    (hg : ContDiffOn ℝ 2 g U) (hh : ContDiffOn ℝ 2 h U)
    (hg_zero : g a = 0) (hg_deriv : deriv g a ≠ 0) (hh_pos : 0 < h a) :
    let z : ℝ → ℝ := fun t ↦ (g t) ^ 2 * h t
    let c : ℝ := (deriv g a) ^ 2 * h a
    0 < c ∧ z a = 0 ∧ deriv z a = 0 ∧ deriv (deriv z) a = 2 * c ∧
      0 < deriv (deriv z) a ∧
      Tendsto (fun t ↦ z t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 c) ∧
      ∃ η : ℝ, 0 < η ∧ Ioo (a - η) (a + η) ⊆ U ∧
        ∀ t : ℝ, |t - a| < η →
          c / 2 * (t - a) ^ 2 ≤ z t ∧ z t ≤ 2 * c * (t - a) ^ 2 ∧
          (z t = 0 ↔ t = a) := by
    dsimp only
    let z : ℝ → ℝ := fun t ↦ (g t) ^ 2 * h t
    let c : ℝ := (deriv g a) ^ 2 * h a
    change 0 < c ∧ z a = 0 ∧ deriv z a = 0 ∧ deriv (deriv z) a = 2 * c ∧
      0 < deriv (deriv z) a ∧
      Tendsto (fun t ↦ z t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 c) ∧ _
    have hc : 0 < c := mul_pos (sq_pos_of_ne_zero hg_deriv) hh_pos
    have hz : z a = 0 := by simp [z, hg_zero]
    have dg (t : ℝ) (ht : t ∈ U) : HasDerivAt g (deriv g t) t :=
      ((hg.differentiableOn (by decide) t ht).differentiableAt
        (hU.mem_nhds ht)).hasDerivAt
    have dh (t : ℝ) (ht : t ∈ U) : HasDerivAt h (deriv h t) t :=
      ((hh.differentiableOn (by decide) t ht).differentiableAt
        (hU.mem_nhds ht)).hasDerivAt
    have dg' : HasDerivAt (deriv g) (deriv (deriv g) a) a :=
      (((hg.deriv_of_isOpen hU (m := 1) (by decide)).differentiableOn
        (by decide) a ha).differentiableAt (hU.mem_nhds ha)).hasDerivAt
    have dh' : HasDerivAt (deriv h) (deriv (deriv h) a) a :=
      (((hh.deriv_of_isOpen hU (m := 1) (by decide)).differentiableOn
        (by decide) a ha).differentiableAt (hU.mem_nhds ha)).hasDerivAt
    let F : ℝ → ℝ := fun t ↦
      (deriv g t * g t + g t * deriv g t) * h t + g t * g t * deriv h t
    have dz (t : ℝ) (ht : t ∈ U) : HasDerivAt z (F t) t := by
      simpa only [z, F, pow_two] using
        ((dg t ht).fun_mul (dg t ht)).fun_mul (dh t ht)
    have hdz : deriv z a = 0 := by
      simpa only [F, hg_zero, mul_zero, zero_mul, zero_add, add_zero] using (dz a ha).deriv
    have dF : HasDerivAt F (2 * c) a := by
      convert (((dg'.mul (dg a ha)).add ((dg a ha).mul dg')).mul (dh a ha)).add
        (((dg a ha).mul (dg a ha)).mul dh') using 1
      simp [c, hg_zero]
      ring
    have hddz : deriv (deriv z) a = 2 * c := by
      apply HasDerivAt.deriv
      apply dF.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds ha] with t ht
      exact (dz t ht).deriv
    have hlim : Tendsto (fun t ↦ z t / (t - a) ^ 2) (𝓝[≠] a) (𝓝 c) := by
      simpa only [slope_fun_def_field, hg_zero, sub_zero, div_pow,
        div_mul_eq_mul_div, z, c] using
        ((dg a ha).tendsto_slope.pow 2).mul
          ((dh a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine ⟨hc, hz, hdz, hddz, by rw [hddz]; linarith, hlim, ?_⟩
    have hb : ∀ᶠ t in 𝓝[≠] a, c / 2 < z t / (t - a) ^ 2 ∧
        z t / (t - a) ^ 2 < 2 * c :=
      ((tendsto_order.mp hlim).1 (c / 2) (by linarith)).and
        ((tendsto_order.mp hlim).2 (2 * c) (by linarith))
    have hb' := eventually_nhdsWithin_iff.mp hb
    have hnear : ∀ᶠ t in 𝓝 a, t ∈ U ∧ (t ≠ a →
        c / 2 < z t / (t - a) ^ 2 ∧ z t / (t - a) ^ 2 < 2 * c) := by
      filter_upwards [hU.mem_nhds ha, hb'] with t ht hbnd
      exact ⟨ht, fun hne ↦ hbnd hne⟩
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨η, hη, ?_, ?_⟩
    · intro t ht
      exact (hball (show t ∈ Metric.ball a η by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2])).1
    · intro t ht
      by_cases hta : t = a
      · subst t
        simp [hg_zero]
      · have hs : 0 < (t - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hta)
        have hbnd := (hball (show t ∈ Metric.ball a η by
          simpa only [Metric.mem_ball, Real.dist_eq] using ht)).2 hta
        have hlo : c / 2 * (t - a) ^ 2 < z t := (lt_div_iff₀ hs).mp hbnd.1
        have hhi : z t < 2 * c * (t - a) ^ 2 := (div_lt_iff₀ hs).mp hbnd.2
        have hzt : 0 < z t := lt_trans (mul_pos (by linarith) hs) hlo
        exact ⟨hlo.le, hhi.le, iff_of_false (ne_of_gt hzt) hta⟩
  refine ⟨base g h a U hU ha hg hh hg_zero hg_deriv hh_pos, ?_⟩
  intro φ u₀ V hV hu hφ hφa hφd
  let W := V ∩ φ ⁻¹' U
  have hW : IsOpen W := hφ.continuousOn.isOpen_inter_preimage hV hU
  have huW : u₀ ∈ W := ⟨hu, by simpa only [mem_preimage, hφa] using ha⟩
  have dg : HasDerivAt g (deriv g a) a :=
    ((hg.differentiableOn (by decide) a ha).differentiableAt
      (hU.mem_nhds ha)).hasDerivAt
  have dφ : HasDerivAt φ (deriv φ u₀) u₀ :=
    ((hφ.differentiableOn (by decide) u₀ hu).differentiableAt
      (hV.mem_nhds hu)).hasDerivAt
  have dgφ : HasDerivAt g (deriv g a) (φ u₀) := by simpa only [hφa] using dg
  have dG : deriv (g ∘ φ) u₀ = deriv g a * deriv φ u₀ := (dgφ.comp u₀ dφ).deriv
  have hG : (g ∘ φ) u₀ = 0 := by simpa only [Function.comp_apply, hφa] using hg_zero
  have hGd : deriv (g ∘ φ) u₀ ≠ 0 := by rw [dG]; exact mul_ne_zero hg_deriv hφd
  have hH : 0 < (h ∘ φ) u₀ := by simpa only [Function.comp_apply, hφa] using hh_pos
  have hc : (deriv (g ∘ φ) u₀) ^ 2 * (h ∘ φ) u₀ =
      ((deriv g a) ^ 2 * h a) * (deriv φ u₀) ^ 2 := by
    rw [dG, Function.comp_apply, hφa]
    ring
  have result :=
    base (g ∘ φ) (h ∘ φ) u₀ W hW huW (hg.comp_inter hφ) (hh.comp_inter hφ) hG hGd hH
  dsimp only at result
  rw [hc] at result
  simpa only [Function.comp_def, W] using result

end Hilbert16
