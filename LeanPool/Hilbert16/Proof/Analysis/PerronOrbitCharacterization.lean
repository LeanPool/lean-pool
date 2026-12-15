/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.PerronIntegralEquivalence
public import LeanPool.Hilbert16.Proof.Analysis.BoundedPerronUniqueness
public import LeanPool.Hilbert16.Proof.Analysis.SaddleHalfLineExtension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded saddle orbits and the Perron equations

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: G09A2D_PerronOrbitCharacterization.

This is the bounded-orbit identification in the chosen Lyapunov–Perron proof of
the invariant-manifold step omitted in the manuscript. The state space `ℝ × ℝ`
has the max norm. Only the nonnegative-time restrictions of the total paths matter.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology NNReal

namespace Hilbert16

/-- The bounded forward trajectories of a small Lipschitz saddle remainder are
exactly the solutions of its stable and unstable Perron integral equations.

Source: §2.4, proof of `lem:dulac`, lines 265–267; the nine proof steps of
G09A2D_PerronOrbitCharacterization, an agent expansion of the omitted
invariant-manifold argument on the route of G09A2_ParametricInvariantGraphs.

The local lets contain the actual vector field, explicit integral operator, and
three predicates; they introduce no new global definitions. `bounded` records
continuity and a finite norm bound on `Ici 0`. `orbit a w` records the initial
stable coordinate and the ordinary ODE on `Ioi 0`. `fixed a w` is the pair of
integral identities on `Ici 0`. The tail is a Lebesgue integral on `Ioi t`;
absolute integrability is a separate conclusion for every bounded input path,
even before the fixed-point or ODE hypothesis is imposed.

The conclusions give, in order: integrability; the equivalence; uniqueness;
the within-derivative ODE and a genuine extension across zero; identification
of a conjugated weighted fixed point; nonnegative time shifts; and shifts of
any finite backward continuation. Uniqueness means equality on `Ici 0`, never
on arbitrary negative-time extensions. The weighted clause includes `beta = 0`;
when `beta > 0` its explicit scaling also gives exponential decay from the
bound on `y`. No existence of a weighted fixed point is assumed implicitly.

Proof:

1. If `M` bounds `w`, Lipschitz continuity and `R 0 = 0` give
`abs ((R (w t)).i) ≤ ell * M`. Apply G09A2D_ExponentialGreenCalculus to each
continuous forcing. Its positive exponential kernels give absolute integrability
of the finite stable integral and the infinite unstable tail, with bounds
`ell*M/mu` and `ell*M/lam`. The remainder need not be differentiable.

2. For an ODE solution, differentiate `exp(mu*t) * (w t).1` on `(0,t)`.
The linear terms cancel, leaving `exp(mu*t) * (R (w t)).1`. The endpoint-continuous
finite FTC M_G09D_InteriorDerivativeIntegral gives its integral as the endpoint
difference without requiring a derivative at zero. Multiply by `exp(-mu*t)`
to obtain the stable integral identity. At `t = 0` it is the initial condition.

3. Differentiate `exp(-lam*t) * (w t).2`. Its derivative is
`exp(-lam*t) * (R (w t)).2`, which is absolutely integrable on each forward tail.
Boundedness of `w` and `lam > 0` make the weighted endpoint tend to zero.
M_G06C_IntegralIoiAtTop therefore gives integral equals minus the initial
weighted value. Multiplication by `-exp(lam*t)` yields the unstable identity.
Equivalently, its finite terminal term is bounded by `M*exp(-lam*(L-t))`,
which vanishes as `L` tends to infinity. This determines the negative sign.

4. Conversely, the scalar Green child differentiates the stable integral as
`-mu*A + f₁` and the positive unstable integral as `lam*B - f₂`.
Since the second component of `P` is `-B`, its derivative is `lam*w₂ + f₂`.
Add the derivative of the stable initial exponential and evaluate its integral
at zero. This proves the equivalence and the same right derivative at zero,
hence the standard `IsIntegralCurveOn` statement on the closed half-line.

5. For two bounded solutions with the same stable coordinate, let
`D = sup (norm (w t - z t))` over `t ≥ 0`. It is finite and nonnegative.
The difference forcings have absolute value at most `ell*D`. Subtraction of
the integral identities and the two Green bounds give component bounds
`ell*D/mu` and `ell*D/lam`. The max norm and supremum give
`D ≤ max(ell/mu,ell/lam)*D`. Strict contraction implies `D = 0`.
This classifies every bounded orbit, without assuming exponential decay.

6. For a bounded weighted path `y`, multiply the conjugated fixed-point identity
by `exp(-beta*t)`. The exponentials cancel and give `w = P a w` on `Ici 0`.
For `beta ≥ 0`, the scaling factor has absolute value at most one there;
thus `w` is bounded and continuous. Apply the equivalence. Its identification
with any other bounded orbit follows from the uniqueness clause.

7. A nonnegative time shift of a bounded orbit is bounded and continuous,
has initial stable coordinate `(w s).1`, and solves the same autonomous ODE
by the affine chain rule. Apply the equivalence and bounded uniqueness.

8. The field `F` is globally Lipschitz with constant
`K = max(mu,lam) + ell`. At `x₀ = w 0`, it has norm at most
`norm (F x₀) + K` on the closed unit ball. Put `L = norm (F x₀) + K + 1`
and `delta = 1/(2*L)`. On `[-delta,delta]` the four Picard–Lindelöf premises
hold: state Lipschitz constant `K`, constant time dependence, norm bound `L`,
and `L*delta ≤ 1`. M_G11B_PicardLindelofClosedInterval gives a local solution
`alpha` through `x₀`, with an ordinary derivative in the interval interior.
M_G14_ODEUniqueOnClosedInterval identifies it with `w` on `[0,delta/2]`,
using the right derivative from step 4 at zero. Splice `alpha` for negative
time with `w` for nonnegative time. The splice equals `alpha` near zero and
has the ordinary ODE derivative throughout some open half-line `(-epsilon,∞)`.
Only Lipschitz hypotheses are used; smooth-field dependence is unnecessary.

9. A continuous backward continuation on `[-T,0]` is bounded on that compact
interval. Combine this with its bounded forward tail. Shifting its origin to
any `s` in `[-T,0]` gives a bounded continuous forward orbit, and the affine
chain rule supplies the ODE for positive shifted time. Apply the equivalence
and then uniqueness. There is no assertion of a globally bounded backward orbit.

The zero remainder gives `(exp(-mu*t)*a,0)` for nonnegative time. The strict
contraction boundary is essential: at `mu = lam = ell = 1` and
`R(u,v) = (0,-v)`, the unstable coordinate can be any constant. Zero Lipschitz
constant is allowed and no proof step divides by it.
-/
theorem perronOrbitCharacterization
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (ell : ℝ≥0) (R : (ℝ × ℝ) → ℝ × ℝ)
    (hR : Continuous R) (hRzero : R 0 = 0) (hRlip : LipschitzWith ell R)
    (hq : max ((ell : ℝ) / mu) ((ell : ℝ) / lam) < 1) :
    let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + R z
    let P : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun a w t ↦
      (Real.exp (-mu * t) * a +
        ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1,
       -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2))
    let bounded : (ℝ → ℝ × ℝ) → Prop := fun w ↦
      ContinuousOn w (Ici 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ M
    let orbit : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦
      (w 0).1 = a ∧ ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (F (w t)) t
    let fixed : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦ EqOn w (P a w) (Ici 0)
    (∀ w, bounded w → ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s ↦ Real.exp (-mu * (t - s)) * (R (w s)).1) volume 0 t ∧
      IntegrableOn (fun s ↦ Real.exp (-lam * (s - t)) * (R (w s)).2) (Ioi t)) ∧
    (∀ a w, bounded w → (orbit a w ↔ fixed a w)) ∧
    (∀ a w z, bounded w → bounded z → orbit a w → orbit a z → EqOn w z (Ici 0)) ∧
    (∀ a w, bounded w → fixed a w →
      IsIntegralCurveOn w (fun _ ↦ F) (Ici 0) ∧
      ∃ (ε : ℝ) (z : ℝ → ℝ × ℝ), 0 < ε ∧ EqOn z w (Ici 0) ∧
        ∀ t ∈ Ioi (-ε), HasDerivAt z (F (z t)) t) ∧
    (∀ (a beta : ℝ) (y : ℝ → ℝ × ℝ), 0 ≤ beta → bounded y →
      let w : ℝ → ℝ × ℝ := fun t ↦ Real.exp (-beta * t) • y t
      (∀ t ∈ Ici (0 : ℝ), y t = Real.exp (beta * t) • P a w t) →
        bounded w ∧ orbit a w ∧ fixed a w) ∧
    (∀ a w, bounded w → orbit a w → ∀ s ∈ Ici (0 : ℝ),
      let v : ℝ → ℝ × ℝ := fun t ↦ w (s + t)
      bounded v ∧ orbit (w s).1 v ∧ fixed (w s).1 v) ∧
    (∀ a w, bounded w → orbit a w → ∀ (T : ℝ), 0 ≤ T → ∀ z : ℝ → ℝ × ℝ,
      ContinuousOn z (Ici (-T)) → EqOn z w (Ici 0) →
      (∀ t ∈ Ioi (-T), HasDerivAt z (F (z t)) t) → ∀ s ∈ Icc (-T) 0,
      let v : ℝ → ℝ × ℝ := fun t ↦ z (s + t)
      bounded v ∧ orbit (z s).1 v ∧ fixed (z s).1 v) := by
  let F : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ (-mu * z.1, lam * z.2) + R z
  let P : ℝ → (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun a w t ↦
    (Real.exp (-mu * t) * a +
      ∫ s in (0 : ℝ)..t, Real.exp (-mu * (t - s)) * (R (w s)).1,
     -(∫ s in Ioi t, Real.exp (-lam * (s - t)) * (R (w s)).2))
  let bounded : (ℝ → ℝ × ℝ) → Prop := fun w ↦
    ContinuousOn w (Ici 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖w t‖ ≤ M
  let orbit : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦
    (w 0).1 = a ∧ ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (F (w t)) t
  let fixed : ℝ → (ℝ → ℝ × ℝ) → Prop := fun a w ↦ EqOn w (P a w) (Ici 0)
  have hequiv : ∀ a w, bounded w → (orbit a w ↔ fixed a w) :=
    (perronIntegralEquivalence mu lam hmu hlam ell R hR hRzero hRlip).1
  have hcurve : ∀ a w, bounded w → fixed a w →
      IsIntegralCurveOn w (fun _ ↦ F) (Ici 0) :=
    (perronIntegralEquivalence mu lam hmu hlam ell R hR hRzero hRlip).2
  refine ⟨?_, hequiv, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw t ht
    obtain ⟨hwc, M, hM, hwM⟩ := hw
    have hb (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) : ‖R (w u)‖ ≤ (ell : ℝ) * M :=
      (hRlip.norm_le_mul hRzero (w u)).trans
        (mul_le_mul_of_nonneg_left (hwM u hu) ell.coe_nonneg)
    have hb1 : ∀ u ∈ Ici (0 : ℝ), |(R (w u)).1| ≤ (ell : ℝ) * M := by
      intro u hu
      exact (norm_fst_le (R (w u))).trans (hb u hu)
    have hb2 : ∀ u ∈ Ici (0 : ℝ), |(R (w u)).2| ≤ (ell : ℝ) * M := by
      intro u hu
      exact (norm_snd_le (R (w u))).trans (hb u hu)
    have hcont := hR.comp_continuousOn hwc
    have H1 := exponentialGreenCalculus mu ((ell : ℝ) * M) hmu
      (mul_nonneg ell.coe_nonneg hM) (fun u ↦ (R (w u)).1) hcont.fst hb1
    have H2 := exponentialGreenCalculus lam ((ell : ℝ) * M) hlam
      (mul_nonneg ell.coe_nonneg hM) (fun u ↦ (R (w u)).2) hcont.snd hb2
    exact ⟨(H1.1 t ht).1, (H2.1 t ht).2⟩
  · intro a w z hw hz hwo hzo
    exact boundedPerronUniqueness mu lam hmu hlam ell R hR hRzero hRlip hq a w z
      hw hz ((hequiv a w hw).mp hwo) ((hequiv a z hz).mp hzo)
  · intro a w hw hfixed
    have hcw := hcurve a w hw hfixed
    exact ⟨hcw, saddleHalfLineExtension mu lam ell R hRlip w hcw⟩
  · intro a beta y hbeta hy
    dsimp only
    intro hyfixed
    let w : ℝ → ℝ × ℝ := fun t ↦ Real.exp (-beta * t) • y t
    obtain ⟨hyc, M, hM, hyM⟩ := hy
    have hwb : bounded w := by
      refine ⟨(Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.smul hyc, M, hM, ?_⟩
      intro t ht
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (by nlinarith [show 0 ≤ t from ht]))).trans (hyM t ht)
    have hwfixed : fixed a w := by
      intro t ht
      change Real.exp (-beta * t) • y t = P a w t
      rw [hyfixed t ht, smul_smul, ← Real.exp_add]
      simp [P, w]
    exact ⟨hwb, (hequiv a w hwb).mpr hwfixed, hwfixed⟩
  · intro a w hw hwo s hs
    let v : ℝ → ℝ × ℝ := fun t ↦ w (s + t)
    have hvb : bounded v := by
      refine ⟨hw.1.comp (continuous_const.add continuous_id).continuousOn ?_, ?_⟩
      · intro t ht
        exact add_nonneg (show 0 ≤ s from hs) (show 0 ≤ t from ht)
      · obtain ⟨M, hM, hwM⟩ := hw.2
        refine ⟨M, hM, fun t ht ↦ hwM (s + t) ?_⟩
        exact add_nonneg (show 0 ≤ s from hs) (show 0 ≤ t from ht)
    have hvo : orbit (w s).1 v := by
      refine ⟨by simp [v], ?_⟩
      intro t ht
      have hd := hwo.2 (s + t) (show 0 < s + t from add_pos_of_nonneg_of_pos hs ht)
      simpa [v, F, Function.comp_def] using hd.scomp t ((hasDerivAt_id t).const_add s)
    exact ⟨hvb, hvo, (hequiv (w s).1 v hvb).mp hvo⟩
  · intro a w hw hwo T hT z hzc hzw hzo s hs
    let v : ℝ → ℝ × ℝ := fun t ↦ z (s + t)
    have hvb : bounded v := by
      refine ⟨hzc.comp (continuous_const.add continuous_id).continuousOn ?_, ?_⟩
      · intro t ht
        change -T ≤ s + t
        linarith [hs.1, show 0 ≤ t from ht]
      · obtain ⟨M, hM, hwM⟩ := hw.2
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hzc.mono (show Icc (-T) 0 ⊆ Ici (-T) from fun t ht ↦ ht.1))
        refine ⟨max M C, hM.trans (le_max_left _ _), ?_⟩
        intro t ht
        by_cases hp : 0 ≤ s + t
        · change ‖z (s + t)‖ ≤ max M C
          rw [hzw hp]
          exact (hwM (s + t) hp).trans (le_max_left _ _)
        · exact (hC (s + t) ⟨by linarith [hs.1, show 0 ≤ t from ht],
            (not_le.mp hp).le⟩).trans (le_max_right _ _)
    have hvo : orbit (z s).1 v := by
      refine ⟨by simp [v], ?_⟩
      intro t ht
      have hd := hzo (s + t) (show -T < s + t by linarith [hs.1, show 0 < t from ht])
      simpa [v, F, Function.comp_def] using hd.scomp t ((hasDerivAt_id t).const_add s)
    exact ⟨hvb, hvo, (hequiv (z s).1 v hvb).mp hvo⟩

end Hilbert16
