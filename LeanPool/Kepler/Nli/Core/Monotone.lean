/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Monotone

Kepler.Nli.Core.Monotone — canonical copies of the A1/A2/A3 duplicate clusters
(NLI reorg P1, lane `nli-p1-core-w1`; scout inventory `NLI-DUP.md` §1).

Each declaration below is a verbatim copy of one source-module copy (signature
and proof body unchanged, whitespace-normalised identical to all copies of the
cluster; the only textual edits are the removal of `private` on A3 and this
header).  The full names are deliberately kept in the original namespaces, so
every existing reference — inside the source module and in downstream
consumers — resolves unchanged:

* `Kepler.NliBanks12.nb12_nonneg_of_deriv` (A1, from `Kepler/NliBanks12.lean`)
* `Kepler.NliBanks12.nb12_arctan_ge_sub`  (A2, from `Kepler/NliBanks12.lean`)
* `Kepler.Text.hasDerivAt_quad`           (A3, from `Kepler/Text/Gamma4Deriv.lean`;
  `private` -> public, B3 precedent `d3c952df`)

The source modules keep a plain `import Kepler.Nli.Core.Monotone` and drop the
copy; the other copies of each cluster (`nb10_*`/`nb11_*` private helpers,
`Gamma4Deriv3`, `Ox3q1hS2aBox5Y4`) stay untouched because their own proof
bodies reference them locally (P1 forbids proof-body edits).

No `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


namespace Kepler.NliBanks12

/-- `f` with `f 0 = 0` and `f' ≥ 0` on `[0,∞)` is nonnegative there. -/
theorem nb12_nonneg_of_deriv {f : ℝ → ℝ}
    (hC : Continuous f) (hD : Differentiable ℝ f) (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        have hlt : 0 < x := by simpa [interior_Ici, Set.mem_Ioi] using hx
        exact hd x hlt.le)
  intro s hs
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rwa [h0] at h

/-- `s - s³/3 ≤ arctan s` for `s ≥ 0`. -/
theorem nb12_arctan_ge_sub {s : ℝ} (hs : 0 ≤ s) :
    s - s ^ 3 / 3 ≤ Real.arctan s := by
  have h := nb12_nonneg_of_deriv (f := fun x : ℝ => Real.arctan x - x + x ^ 3 / 3)
    (hC := Real.continuous_arctan.sub continuous_id |>.add (continuous_pow 3 |>.div_const 3))
    (hD := Real.differentiable_arctan.sub differentiable_id |>.add (differentiable_pow 3
      |>.div_const 3))
    (h0 := by simp)
    (hd := by
      intro x _
      have hderiv : HasDerivAt (fun y : ℝ => Real.arctan y - y + y ^ 3 / 3)
          (1 / (1 + x ^ 2) - 1 + x ^ 2) x := by
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
          have := (hasDerivAt_pow 3 x).div_const 3
          simpa [pow_succ] using this
        exact ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add h3
      rw [hderiv.deriv]
      have : 1 / (1 + x ^ 2) - 1 + x ^ 2 = x ^ 4 / (1 + x ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity) s hs
  linarith

end Kepler.NliBanks12

namespace Kepler.Text

/-- Derivative of a quadratic, in the `a*(q*q) + (b*q+c)` normal form. -/
theorem hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun q : ℝ => a * (q * q) + (b * q + c)) (a * (x + x) + b) x := by
  have h1 : HasDerivAt (fun q : ℝ => q * q) (x + x) x := by
    exact HasDerivAt.congr_deriv
      ((hasDerivAt_id x).mul (hasDerivAt_id x)) (by norm_num)
  have h2 : HasDerivAt (fun q : ℝ => b * q + c) (b * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul b).add (hasDerivAt_const (x := x) (c := c))
  exact HasDerivAt.congr_deriv ((h1.const_mul a).add h2) (by norm_num)

end Kepler.Text

/-! ## Audit -/
