/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothWeightedPerronPaths
public import Mathlib.Analysis.ODE.Basic
public import LeanPool.Hilbert16.Proof.Analysis.UnstableCutoffGraph

/-!
# Realizing smooth weighted paths as invariant saddle graphs

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267.
This isolates orbit realization after construction of smooth weighted fixed paths.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Hilbert16

/-- Realize supplied smooth weighted stable paths as local invariant graphs.
The stable graph is explicitly the second coordinate of the supplied path at zero;
the unstable graph is obtained by the same construction after reversing time and
exchanging the two coordinates.

Source: Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–267; the
agent expansion G09A2F_CutoffInvariantGraphs, steps 2–5. This is a pending
analytic realization obligation, not a completed invariant-manifold theorem.

Proof:
1. Set hs(p,b)=(y(p,b)(0)).2. Bounded linear evaluation and the second projection
preserve joint smoothness. The supplied zero and derivative formulas give hs(p,0)=0
and deriv hs(p,0)=0. The supplied first-coordinate formula gives y(p,b)(0)=(b,hs(p,b)).
The norm bound implies ||(b,hs(p,b))||≤(8/7)|b|<r/2 whenever |b|<r/4.
2. Extend y(p,b) to real integration variables by the continuous clamp max(0,t),
and let w(t)=exp(-(m/2)t)y(p,b)(max(0,t)). This is a bounded continuous path on
[0,infinity). Multiply the supplied integral formulas by exp(-(m/2)t), move this
constant through the interval and tail integrals, and combine exponentials.
On their integration domains the clamp equals the integration variable. Thus w
satisfies the unweighted Perron equations. Rates are at least m>0 and the
unweighted contraction factor is ≤1/16. Apply perronOrbitCharacterization to get
an actual orbit and an extension across zero. The weighted bound gives
||w(t)||≤(8/7)|b|exp(-(m/2)t)≤2|b|exp(-(m/2)t), convergence to zero, and a strict
r/2 bound for t≥0. Continuity of the extension at zero gives a smaller negative
interval in ball(0,r). On this interval and the whole positive half-line, R=N;
hence the extension solves the original field and satisfies the required bounds.
3. For an original-field integral curve confined to ball(0,r) on [0,infinity),
the equality R=N makes it a bounded cutoff-field orbit. IsIntegralCurveOn gives
continuity on the closed half-line and actual derivatives at its interior points.
The bounded uniqueness clause of perronOrbitCharacterization identifies it with
w having the same initial first coordinate. In particular its initial second
coordinate equals hs; this argument assumes boundedness, not exponential decay.
4. Small positive time shifts of the constructed orbit are bounded forward
orbits. Small negative shifts are bounded too: choose a closed segment of the
negative extension, use its compactness, and join it to the bounded positive tail.
Use the positive and negative continuation-shift clauses of
perronOrbitCharacterization. Continuity keeps the shifted stable coordinate in
(-r/4,r/4) near zero; bounded uniqueness puts each shifted initial point on hs.
For any other original-field local integral curve through this graph point,
continuity confines it to ball(0,r) near zero, so it solves the cutoff equation
there. The cutoff vector field is globally Lipschitz (linear part plus the given
Lipschitz remainder). ODE_solution_unique_of_eventually therefore identifies its
germ with the constructed extended orbit. This gives the required local invariance.
5. Repeat steps 1–4 for rates (lam,mu) and remainder
Rrev(p,(u,v))=(-R(p,(v,u)).2,-R(p,(v,u)).1), with Nrev defined identically.
Coordinate exchange and negation are linear isometries. Chain rules preserve
smoothness and zero jets; composing each iterated derivative with these isometries
preserves its norm bound, so the same m,r and derivative bounds work. The plateau
identity and Lipschitz constant also persist. Apply smoothWeightedPerronPaths to
this reversed data, then the arguments in steps 1–4, without invoking the present
theorem recursively. Its stable graph defines hu. Transform the constructed path
by t↦-t and coordinate exchange. The chain rule converts its equation to the
original one; exp(-(m/2)(-t))=exp((m/2)t) and t↦-t sends atBot to atTop.
The same transformation converts a backward confined curve to a forward confined
one and converts local integral curves in both directions. This proves all unstable
clauses with exactly the same parameter domain and radius. No global assumptions
on N, nonresonance, or decay of arbitrary confined curves have been introduced.
-/
theorem cutoffInvariantGraphsFromStablePaths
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
      ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M)
    (y : Q → ℝ → BoundedContinuousFunction (Ici (0 : ℝ)) (ℝ × ℝ))
    (hysmooth : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ y z.1 z.2) (V ×ˢ univ))
    (hynorm : ∀ p ∈ V, ∀ b, ‖y p b‖ ≤ (8 / 7 : ℝ) * |b|)
    (hyzero : ∀ p ∈ V, y p 0 = 0)
    (hyinitial : ∀ p ∈ V, ∀ b, (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).1 = b)
    (hyderiv : ∀ p ∈ V, ∀ t : Ici (0 : ℝ),
      HasDerivAt (fun b ↦ y p b t) (Real.exp (-(mu p - m / 2) * (t : ℝ)), 0) 0)
    (_hyintegrable : ∀ p ∈ V, ∀ b, ∀ t : Ici (0 : ℝ),
      let c : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
      let S : ℝ → ℝ × ℝ := fun s ↦
        Real.exp ((m / 2) * s) • R p (Real.exp (-(m / 2) * s) • y p b (c s))
      IntervalIntegrable
        (fun s ↦ Real.exp (-(mu p - m / 2) * ((t : ℝ) - s)) * (S s).1)
        volume 0 (t : ℝ) ∧
      IntegrableOn
        (fun s ↦ Real.exp (-(lam p + m / 2) * (s - (t : ℝ))) * (S s).2)
        (Ioi (t : ℝ)))
    (hyfixed : ∀ p ∈ V, ∀ b, ∀ t : Ici (0 : ℝ),
      let c : ℝ → Ici (0 : ℝ) := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
      let S : ℝ → ℝ × ℝ := fun s ↦
        Real.exp ((m / 2) * s) • R p (Real.exp (-(m / 2) * s) • y p b (c s))
      y p b t =
        (Real.exp (-(mu p - m / 2) * (t : ℝ)) * b +
          ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-(mu p - m / 2) * ((t : ℝ) - s)) * (S s).1,
         -(∫ s in Ioi (t : ℝ),
            Real.exp (-(lam p + m / 2) * (s - (t : ℝ))) * (S s).2))) :
    let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
    let a := r / 4
    let beta := m / 2
    let C : ℝ := 2
    let hs : Q → ℝ → ℝ := fun p b ↦ (y p b ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩).2
    ∃ hu : Q → ℝ → ℝ,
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
  obtain ⟨hss, hjs, hbs, hos, hcs, his⟩ :=
    stableCutoffGraphFromWeightedPaths V m r hm hr mu lam hrates N R
      hagree (fun p hp ↦ (hjet p hp).1) hlip y hysmooth hynorm hyzero hyinitial hyderiv hyfixed
  obtain ⟨hu, hus, hju, hbu, hou, hcu, hiu⟩ :=
    unstableCutoffGraph V hV m r hm hr mu lam hmu hlam hrates N R
      hR hagree hjet hlip hbounds
  refine ⟨hu, hss, hus, ?_, ?_, hos, hou, hcs, hcu, his, hiu⟩
  · intro p hp
    exact ⟨(hjs p hp).1, (hju p hp).1, (hjs p hp).2, (hju p hp).2⟩
  · intro p hp b hb
    exact ⟨hbs p hp b hb, hbu p hp b hb⟩

end Hilbert16
