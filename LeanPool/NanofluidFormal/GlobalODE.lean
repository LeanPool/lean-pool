/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Order.Compact
public import LeanPool.NanofluidFormal.Upstream.GlobalExistence

/-!
Global existence for ODEs that are uniformly Lipschitz in the state variable.

The global existence theorems are proved once, in `Upstream/GlobalExistence.lean`
(`ODE.exists_isIntegralCurveOn_Icc_of_lipschitzWith` and `_Ici_`), in terms of Mathlib's
`IsIntegralCurveOn`. This file restates them with the derivative condition spelled out, as the
rest of the project uses them, and adds the scalar second-order linear equation:

* `exists_hasDerivWithinAt_Icc`: a solution exists on the whole of `[a, b]`;
* `exists_hasDerivWithinAt_Ici`: if the Lipschitz bound holds on every `[a, T]`, a solution exists
  on `[a, ∞)`;
* `exists_linear_second_order`, `linear_second_order_unique`: the scalar linear equation
  `H'' + p H' + q H = 0` with `p, q` continuous on `[a, ∞)` has a unique solution with
  arbitrary `H(a)`, `H'(a)`.

These statements are independent of the physical problem and are natural Mathlib material.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal

namespace Nanofluid.GlobalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Global existence on a compact interval.** If `f t` is `K`-Lipschitz for every
`t ∈ [a, b]` and `t ↦ f t x` is continuous on `[a, b]` for every `x`, then for every initial value
there is a solution of `x' = f(t, x)` on the whole interval `[a, b]`. This is
`ODE.exists_isIntegralCurveOn_Icc_of_lipschitzWith` with `IsIntegralCurveOn` unfolded. -/
theorem exists_hasDerivWithinAt_Icc {f : ℝ → E → E} {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (f · x) (Icc a b)) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t :=
  ODE.exists_isIntegralCurveOn_Icc_of_lipschitzWith hab hlip hcont x₀

/-- **Global existence on a half-line.** If for every `T` the field `f t` is uniformly Lipschitz
for `t ∈ [a, T]`, and `t ↦ f t x` is continuous on `[a, ∞)`, then for every initial value there
is a solution of `x' = f(t, x)` on `[a, ∞)`. This is
`ODE.exists_isIntegralCurveOn_Ici_of_lipschitzWith` with `IsIntegralCurveOn` unfolded. -/
theorem exists_hasDerivWithinAt_Ici {f : ℝ → E → E} {a : ℝ}
    (hlip : ∀ T, ∃ K : ℝ≥0, ∀ t ∈ Icc a T, LipschitzWith K (f t))
    (hcont : ∀ x, ContinuousOn (f · x) (Ici a)) (x₀ : E) :
    ∃ α : ℝ → E, α a = x₀ ∧ ∀ t ∈ Ici a, HasDerivWithinAt α (f t (α t)) (Ici a) t :=
  ODE.exists_isIntegralCurveOn_Ici_of_lipschitzWith hlip hcont x₀

/-- The first-order system of `H'' + p H' + q H = 0` is uniformly Lipschitz on compact time
intervals when `p, q` are continuous. -/
lemma lipschitz_linear_second_order {p q : ℝ → ℝ} {a : ℝ} (hp : ContinuousOn p (Ici a))
    (hq : ContinuousOn q (Ici a)) (T : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a T,
      LipschitzWith K (fun x : ℝ × ℝ => (x.2, -(p t * x.2) - q t * x.1)) := by
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := a) (b := T)).exists_bound_of_continuousOn
    (hp.mono Icc_subset_Ici_self)
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := a) (b := T)).exists_bound_of_continuousOn
    (hq.mono Icc_subset_Ici_self)
  refine ⟨⟨1 + max P 0 + max Q 0, by positivity⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hPt : |p t| ≤ max P 0 := (by simpa using hP t ht : |p t| ≤ P).trans (le_max_left _ _)
  have hQt : |q t| ≤ max Q 0 := (by simpa using hQ t ht : |q t| ≤ Q).trans (le_max_left _ _)
  simp only [Prod.dist_eq, Real.dist_eq]
  set d := max |x.1 - y.1| |x.2 - y.2|
  have hd1 : |x.1 - y.1| ≤ d := le_max_left _ _
  have hd2 : |x.2 - y.2| ≤ d := le_max_right _ _
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd1
  change max |x.2 - y.2| |-(p t * x.2) - q t * x.1 - (-(p t * y.2) - q t * y.1)| ≤
    (1 + max P 0 + max Q 0) * d
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg (le_max_right P 0) hd0, mul_nonneg (le_max_right Q 0) hd0]
  · have e : -(p t * x.2) - q t * x.1 - (-(p t * y.2) - q t * y.1) =
        -(p t * (x.2 - y.2)) - q t * (x.1 - y.1) := by ring
    rw [e]
    calc |-(p t * (x.2 - y.2)) - q t * (x.1 - y.1)|
        ≤ |p t * (x.2 - y.2)| + |q t * (x.1 - y.1)| := by
          have := abs_sub (-(p t * (x.2 - y.2))) (q t * (x.1 - y.1))
          rwa [abs_neg] at this
      _ = |p t| * |x.2 - y.2| + |q t| * |x.1 - y.1| := by rw [abs_mul, abs_mul]
      _ ≤ max P 0 * d + max Q 0 * d := by gcongr
      _ ≤ (1 + max P 0 + max Q 0) * d := by nlinarith

/-- **Linear second-order equations.** If `p, q` are continuous on `[a, ∞)`, then for any
`h₀, h₁` there is a solution of `H'' + p H' + q H = 0` on `[a, ∞)` with `H(a) = h₀`,
`H'(a) = h₁` (one-sided derivatives at `a`). -/
theorem exists_linear_second_order {p q : ℝ → ℝ} {a : ℝ} (hp : ContinuousOn p (Ici a))
    (hq : ContinuousOn q (Ici a)) (h₀ h₁ : ℝ) :
    ∃ H H' : ℝ → ℝ, H a = h₀ ∧ H' a = h₁ ∧ ∀ t ∈ Ici a,
      HasDerivWithinAt H (H' t) (Ici a) t ∧
      HasDerivWithinAt H' (-(p t * H' t) - q t * H t) (Ici a) t := by
  set f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => (x.2, -(p t * x.2) - q t * x.1) with hf
  have hlip : ∀ T, ∃ K : ℝ≥0, ∀ t ∈ Icc a T, LipschitzWith K (f t) :=
    fun T => lipschitz_linear_second_order hp hq T
  have hcont : ∀ x, ContinuousOn (f · x) (Ici a) := fun x =>
    continuousOn_const.prodMk ((hp.mul continuousOn_const).neg.sub (hq.mul continuousOn_const))
  obtain ⟨α, hα0, hα⟩ := exists_hasDerivWithinAt_Ici hlip hcont (h₀, h₁)
  refine ⟨fun t => (α t).1, fun t => (α t).2, by simp [hα0], by simp [hα0], fun t ht => ⟨?_, ?_⟩⟩
  · exact (hα t ht).fst
  · exact (hα t ht).snd

/-- **Uniqueness for linear second-order equations.** If `p, q` are continuous on `[a, ∞)` and
`(H, H')`, `(G, G')` solve `H'' + pH' + qH = 0` on `[a, b]` (one-sided derivatives within
`[a, b]`) with the same initial data at `a`, then they agree on `[a, b]`. -/
theorem linear_second_order_unique {p q : ℝ → ℝ} {a b : ℝ} (hp : ContinuousOn p (Ici a))
    (hq : ContinuousOn q (Ici a)) {H H' G G' : ℝ → ℝ}
    (hH : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t ∧
      HasDerivWithinAt H' (-(p t * H' t) - q t * H t) (Icc a b) t)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t ∧
      HasDerivWithinAt G' (-(p t * G' t) - q t * G t) (Icc a b) t)
    (h0 : H a = G a) (h1 : H' a = G' a) : ∀ t ∈ Icc a b, H t = G t ∧ H' t = G' t := by
  obtain ⟨K, hK⟩ := lipschitz_linear_second_order hp hq b
  set f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => (x.2, -(p t * x.2) - q t * x.1) with hf
  have hnhds : ∀ t ∈ Ico a b, Icc a b ∈ 𝓝[Ici t] t := fun t ht =>
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun y hy => ⟨ht.1.trans hy.2, le_of_lt hy.1⟩⟩
  have hα : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (H s, H' s)) (f t (H t, H' t)) (Icc a b) t :=
    fun t ht => (hH t ht).1.prodMk (hH t ht).2
  have hβ : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (G s, G' s)) (f t (G t, G' t)) (Icc a b) t :=
    fun t ht => (hG t ht).1.prodMk (hG t ht).2
  have heq := ODE_solution_unique_of_mem_Icc_right (v := f) (s := fun _ => univ) (K := K)
    (f := fun s => (H s, H' s)) (g := fun s => (G s, G' s))
    (fun t ht => (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun _ _ => mem_univ _) (by simp [h0, h1])
  intro t ht
  have := heq ht
  simp only [Prod.mk.injEq] at this
  exact this

end Nanofluid.GlobalODE
