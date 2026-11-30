/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import LeanPool.Hilbert16.Proof.Analysis.CutoffInvariantGraphsFromStablePaths

/-!
# Local invariant graphs from a prepared global saddle remainder

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267;
G09A2_ParametricInvariantGraphs, Lyapunov–Perron proof steps 2–7.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Realize the smooth Perron fixed paths as stable and unstable graphs of the
original field inside the cutoff plateau. The constants are fixed explicitly:
`beta = m/2`, `C = 2`, and `a = r/4`.

Source: §2.4, proof of `lem:dulac`, lines 265–267. This is an agent expansion of
the omitted invariant-manifold argument, using precisely the parent proof route.
There is no claim here of a completed formal stable-manifold proof.

Proof:
1. Apply `weightedPerronOperator` with both lower spectral bounds equal to `m`,
`ell=m/16`, and `beta=m/2`. Uniform derivative bounds on V restrict to every compact
subset of V. The contraction factor is max(1/8,1/24)=1/8. Reassociate the operator
arguments as ((p,b),y) and apply `smoothContractionFixedPoint` on V × ℝ. Obtain one
jointly smooth fixed path y(p,b), with norm at most (8/7)|b|. Uniqueness makes y(p,0)
zero. Define hs(p,b) as the second component of y(p,b)(0); bounded linear evaluation
proves joint smoothness. The fixed-point derivative formula and the zero state
jet of the operator give the b derivative at zero as
(exp(-(mu(p)-beta)t),0); hence hs has zero value and b derivative at zero. The
stable integral at t=0 gives the first initial coordinate exactly b.
2. Undo the weight w(t)=exp(-beta*t)y(p,b)(t). The weighted operator's explicit
integral formulas become the unconjugated Perron equations: move exp(-beta*t)
through each integral and combine exponents. The absolute integrability supplied
by the operator justifies these scalar factors, including the infinite tail.
`perronOrbitCharacterization` gives a bounded actual orbit and an extension across
zero. Its norm is at most (8/7)|b| exp(-beta*t), hence at most 2|b| exp(-beta*t).
For |b|<r/4 this lies strictly in the r/2 ball for t>=0. By continuity at zero,
shorten the extension so its negative segment stays in the r ball as well. On
that ball R=N, so the extended orbit solves the original field. The exponential
bound implies convergence to zero. This also places all graph points in the ball.
3. An original-field orbit confined to the r ball on [0,infinity) is a bounded
cutoff orbit: `IsIntegralCurveOn` gives endpoint continuity and ordinary derivatives
in the interior. The unweighted contraction factor is at most 1/16. The bounded
uniqueness clause of `perronOrbitCharacterization` identifies this orbit with the
constructed one having the same stable coordinate. No decay is assumed here.
4. For the constructed extended orbit, small nonnegative shifts and small negative
shifts still have bounded forward tails. For the latter use a compact initial
negative segment and the continuation-shift clause of `perronOrbitCharacterization`.
Continuity keeps the new stable coordinate in (-r/4,r/4), and bounded uniqueness
puts the shifted initial point on hs. For an arbitrary local integral curve
through the same graph point, local uniqueness for the globally Lipschitz cutoff
field identifies it with this orbit near zero. Continuity first confines that
curve to the r ball, where the two vector fields agree. This proves the asserted
local invariance for every original-field local integral curve.
5. Apply steps 1–4 to the reversed and exchanged field. Its rates are (lam,mu)
and remainder R'(p,(u,v))=(-R(p,(v,u)).2,-R(p,(v,u)).1). The coordinate swap and
negation are linear isometries, so the zero jets, Lipschitz constant, uniform mixed
derivative bounds and joint smoothness persist on the same V. Define hu from its
stable graph. Swap coordinates back and put original time equal to minus reversed
time. This gives the negative-time orbit, exp(beta*t) decay, convergence at atBot,
backward confinement and two-sided local invariance, with the identical m,r and V.
No intersection over smoothness orders or parameter-dependent radii is required.

Edge cases: R=0 gives the diagonal exponentials and zero graphs; m>0 and r>0
are essential; V may be empty and the parameter space may have dimension zero.
There is no nonresonance hypothesis and no bound shared by all derivative orders.
-/
theorem cutoffInvariantGraphs
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (V : Set Q) (hV : IsOpen V) (m r : ℝ) (hm : 0 < m) (hr : 0 < r)
    (mu lam : Q → ℝ) (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, m ≤ mu p ∧ m ≤ lam p)
    (N R : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hR : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (V ×ˢ univ))
    (hagree : ∀ p ∈ V, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, R p z = N p z)
    (hjet : ∀ p ∈ V, R p 0 = 0 ∧ fderiv ℝ (R p) 0 = 0)
    (hlip : ∀ p ∈ V, LipschitzWith (Real.toNNReal (m / 16)) (R p))
    (hbounds : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ V, ∀ w,
      ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M) :
    let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
    let a := r / 4
    let beta := m / 2
    let C : ℝ := 2
    ∃ hs hu : Q → ℝ → ℝ,
      let J := Ioo (-a) a
      let B := Metric.ball (0 : ℝ × ℝ) r
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ hs z.1 z.2) (V ×ˢ J) ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ hu z.1 z.2) (V ×ˢ J) ∧
      (∀ p ∈ V, hs p 0 = 0 ∧ hu p 0 = 0 ∧ deriv (hs p) 0 = 0 ∧ deriv (hu p) 0 = 0) ∧
      (∀ p ∈ V, ∀ b ∈ J, (b, hs p b) ∈ B ∧ (hu p b, b) ∈ B) ∧
      (∀ p ∈ V, ∀ b ∈ J, ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ),
        0 < ε ∧ γ 0 = (b, hs p b) ∧
        (∀ t ∈ Ioi (-ε), γ t ∈ B ∧ HasDerivAt γ (Y p (γ t)) t) ∧
        (∀ t, 0 ≤ t → ‖γ t‖ ≤ C * |b| * Real.exp (-beta * t)) ∧
        Tendsto γ atTop (𝓝 0)) ∧
      (∀ p ∈ V, ∀ b ∈ J, ∃ (ε : ℝ) (γ : ℝ → ℝ × ℝ),
        0 < ε ∧ γ 0 = (hu p b, b) ∧
        (∀ t ∈ Iio ε, γ t ∈ B ∧ HasDerivAt γ (Y p (γ t)) t) ∧
        (∀ t, t ≤ 0 → ‖γ t‖ ≤ C * |b| * Real.exp (beta * t)) ∧
        Tendsto γ atBot (𝓝 0)) ∧
      (∀ p ∈ V, ∀ γ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn γ (fun _ ↦ Y p) (Ici 0) →
        (∀ t, 0 ≤ t → γ t ∈ B) → (γ 0).1 ∈ J → (γ 0).2 = hs p (γ 0).1) ∧
      (∀ p ∈ V, ∀ γ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn γ (fun _ ↦ Y p) (Iic 0) →
        (∀ t, t ≤ 0 → γ t ∈ B) → (γ 0).2 ∈ J → (γ 0).1 = hu p (γ 0).2) ∧
      (∀ p ∈ V, ∀ b ∈ J, ∀ γ : ℝ → ℝ × ℝ,
        γ 0 = (b, hs p b) → IsIntegralCurveAt γ (fun _ ↦ Y p) 0 →
        ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).1 ∈ J ∧ (γ t).2 = hs p (γ t).1) ∧
      (∀ p ∈ V, ∀ b ∈ J, ∀ γ : ℝ → ℝ × ℝ,
        γ 0 = (hu p b, b) → IsIntegralCurveAt γ (fun _ ↦ Y p) 0 →
        ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).2 ∈ J ∧ (γ t).1 = hu p (γ t).2) := by
  obtain ⟨y, hysmooth, hynorm, hyzero, hyinitial, hyderiv, hyintegrable, hyfixed⟩ :=
    smoothWeightedPerronPaths V hV m hm mu lam hmu hlam hrates R hR hjet hlip hbounds
  obtain ⟨hu, hgraphs⟩ :=
    cutoffInvariantGraphsFromStablePaths V hV m r hm hr mu lam hmu hlam hrates N R
      hR hagree hjet hlip hbounds y hysmooth hynorm hyzero hyinitial hyderiv
      hyintegrable hyfixed
  exact ⟨fun p b ↦ (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).2, hu, hgraphs⟩

end Hilbert16
