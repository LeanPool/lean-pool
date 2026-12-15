/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.UniformSaddleCutoff
public import LeanPool.Hilbert16.Proof.Analysis.CutoffInvariantGraphs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Smooth parameter-dependent stable and unstable graphs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: G09A2_ParametricInvariantGraphs.

The theorem supplies the invariant graphs used for axis straightening and the fixed
eigenframe graphs used for the Melnikov endpoint variation. Its hypotheses concern
only a smooth field with a diagonal saddle linearization. Graphs, actual trajectories,
local invariance, confinement characterization and joint parameter smoothness are
conclusions. The proof follows the specified Lyapunov–Perron route.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A smooth family with diagonal saddle linearization has jointly smooth local
stable and unstable graphs, with actual exponentially converging half-orbits.

Source: §2.4, lines 265–267, and the eight proof steps of
G09A2_ParametricInvariantGraphs. The infinite-time parameter argument is an explicit
expansion of the stable-manifold step omitted in the source.

`a` is the graph coordinate radius; `r` is the common state confinement radius.
The state norm on `ℝ × ℝ` is the max norm. The constants `beta > 0` and `C ≥ 1`
work on one parameter neighborhood. The strict bound `C * a < r` leaves room to
extend each half-orbit slightly across time zero. The resulting total curves solve
the original field on an open half-line containing zero, and no assertion is made
about their arbitrary extensions beyond that domain.

The confinement clauses impose no convergence hypothesis: every half-orbit staying
in the state ball, with its relevant initial coordinate in the graph interval,
starts on the corresponding graph. The two `IsIntegralCurveAt` clauses express
local invariance for any actual trajectory through a graph point in both time
directions. Bounds on joint iterated derivatives are given on arbitrary compact
subsets of the graph domain, hence on every smaller compact rectangle. A separate
finite bound is chosen for each order; the graphs and their domain remain fixed.

Proof:

1. By continuity and positivity of the two rates, choose a parameter neighborhood
where both are at least `m > 0`. G09A2A_SmallSmoothCutoff gives a smaller neighborhood
with compact closure and a fixed smooth state cutoff of the remainder. The new
remainder `R` equals `N` in a ball of radius `rho`, is zero outside a larger ball,
retains its zero value and state derivative at zero, and has arbitrarily small
global state Lipschitz constant `ell`. In estimating its derivative, include the
cutoff derivative: its `O(1/rho)` factor multiplies `N = O(epsilon * rho)`.
Choose `ell < m/8` and `beta = m/2`. Both the positively weighted and unweighted
Perron maps contract, including after time reversal and coordinate exchange.
All finite mixed derivatives of `R` are bounded on compact parameter sets, and
all pure parameter derivatives vanish at state zero.

2. Use the existing Banach space of bounded continuous paths on `[0,infinity)`
with values in `ℝ × ℝ`. The weighted path is represented explicitly by
`w(t) = exp(-beta*t) y(t)`. G09A2B_WeightedPerronOperator constructs the conjugated
Perron map. Before conjugation, its components are
`exp(-mu(p)*t)*b + integral_0^t exp(-mu(p)*(t-s))*R1(p,w(s)) ds` and
`-integral_t^infinity exp(-lam(p)*(s-t))*R2(p,w(s)) ds`.
Its contraction constant is bounded by
`q = max(ell/(m-beta), ell/(m+beta)) < 1/4`.
The child proves smoothness into the Banach sup norm: pure parameter derivatives
retain a vanishing state factor, state derivatives act on decaying increments,
and polynomial factors from differentiating exponential kernels are controlled
by their strictly positive gaps. This is not a consequence of pointwise smoothness
or finite-time ODE smooth dependence alone.

3. Apply G09A2C_SmoothContractionFixedPoint with parameter `(p,b)`. The fixed point
`y(p,b)` is jointly smooth and has norm at most `abs(b)/(1-q)`. Its proof uses the
residual derivative `I-D_y Phi`, the Neumann-series inverse and the Banach implicit
function theorem. Fixed-point uniqueness identifies every local implicit solution
with one selector, with no intersection of successively shrinking smoothness domains.
Define `hs(p,b)` as the second coordinate of `y(p,b)(0)`. Evaluation is bounded
linear, so this graph is jointly smooth. At `b=0` the fixed point is zero; since
`D_w R(p,0)=0`, differentiating in `b` gives the path
`(exp(-(mu(p)-beta)*t),0)`. Thus `hs(p,0)=0` and `deriv (hs p) 0=0`.
The first integral equation gives the stable initial coordinate exactly `b`.

4. Undo the weight. G09A2D_PerronOrbitCharacterization differentiates the integral
equations to give the actual cut-off ODE and the bound
`norm(w(t)) ≤ abs(b)*exp(-beta*t)/(1-q)` for `t ≥ 0`. Choose `C=1/(1-q)` and
a positive graph radius `a` with `C*a < rho/2`. The whole forward orbit remains
inside the cutoff-one region, so it solves the original field and tends to zero.
Take a common state radius `r` inside that region with `C*a < r` and with the
parameter/state product contained in `Ω`. G09D gives a finite local continuation
across zero; uniqueness glues it to the constructed forward orbit. Continuity and
the strict margin keep the short negative segment inside the state ball. This
gives the open-half-line trajectory statement, including ordinary derivatives
at zero. The graph points themselves belong to the same ball by the initial bound.

5. Every original-field forward half-orbit confined to this ball is a bounded
solution of the cut-off field. G09A2D compares bounded solutions in the unweighted
sup norm: their difference is at most
`max(ell/m,ell/m)` times itself, so it vanishes. Its initial stable coordinate
therefore determines the already constructed Perron trajectory and puts its
initial point on `hs`. No exponential decay is assumed for the comparison path.
An `IsIntegralCurveOn` witness is continuous at the half-line endpoint and solves
the ordinary ODE in the interior, as needed for this characterization.

6. Time shifts of the constructed forward orbit are bounded solutions with their
new stable initial coordinate. The same uniqueness argument identifies them with
the corresponding graph trajectories. A sufficiently short negative continuation
has a bounded finite initial segment and the bounded forward tail, so the argument
also applies to negative shifts. Hence the graph is locally invariant. For any
other `IsIntegralCurveAt` through the graph point, local ODE uniqueness identifies
it with this continuation near zero; continuity keeps the relevant coordinate
in the graph interval and the path in the state ball. Differentiating the graph
identity at zero gives `Y2 = hs_prime * Y1`, with the stated signs.

7. Reverse time and exchange the two coordinates. The transformed field is
`(-lam(p)*u,mu(p)*v) + (-R2(p,v,u),-R1(p,v,u))`. This preserves the max-norm
Lipschitz constant and the zero first jet. Repeat the construction with the same
lower bound `m` and `beta`; swap the resulting stable graph back to obtain
`(hu(p,b),b)`. Original time is the negative of reversed time, so the decay bound
is `C*abs(b)*exp(beta*t)` for `t ≤ 0`, the limit is at negative infinity, and
the tangency equation is `Y1 = hu_prime * Y2`. Intersect the two finitely many
parameter neighborhoods and choose smaller common radii and a larger common
`C` if necessary, then reduce `a` to preserve `C*a < r`. Both zero-jet identities,
confinement statements and local invariance properties remain valid.

8. Joint smoothness on the open graph domain makes each joint iterated derivative
continuous there. Apply the general `IsCompact.exists_bound_of_continuousOn`
recorded by M_G10 to each of the two derivatives on a compact subset, and take
the maximum of the two bounds and zero. The same graphs and open domain work
at every finite order. This uses the general Mathlib compact-set theorem, not
only the real-interval specialization in that leaf's prose.

The zero remainder gives the zero graphs and diagonal exponential trajectories.
Zero-dimensional parameter spaces are allowed. Resonances, unequal rates, and
arbitrary positive saddle ratios are allowed; no smooth linearization is claimed.
-/
theorem parametricInvariantGraphs
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (p₀ : Q) (hp₀ : p₀ ∈ U)
    (Ω : Set (Q × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (hzero_mem : ∀ p ∈ U, (p, (0 : ℝ × ℝ)) ∈ Ω)
    (mu lam : Q → ℝ) (hmu : ContDiffOn ℝ ∞ mu U) (hlam : ContDiffOn ℝ ∞ lam U)
    (hrates : ∀ p ∈ U, 0 < mu p ∧ 0 < lam p)
    (N : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hN : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ N z.1 z.2) Ω)
    (hNzero : ∀ p ∈ U, N p 0 = 0)
    (hNderiv : ∀ p ∈ U, fderiv ℝ (N p) 0 = 0) :
    let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
    ∃ (V : Set Q) (a r beta C : ℝ) (hs hu : Q → ℝ → ℝ),
      let J := Ioo (-a) a
      let B := Metric.ball (0 : ℝ × ℝ) r
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      0 < a ∧ 0 < r ∧ 0 < beta ∧ 1 ≤ C ∧ C * a < r ∧
      (∀ p ∈ V, beta < mu p ∧ beta < lam p) ∧
      (∀ p ∈ V, ∀ z ∈ B, (p, z) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ hs z.1 z.2) (V ×ˢ J) ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ hu z.1 z.2) (V ×ˢ J) ∧
      (∀ p ∈ V, hs p 0 = 0 ∧ hu p 0 = 0 ∧ deriv (hs p) 0 = 0 ∧ deriv (hu p) 0 = 0) ∧
      (∀ p ∈ V, ∀ b ∈ J, (b, hs p b) ∈ B ∧ (hu p b, b) ∈ B) ∧
      (∀ p ∈ V, ∀ b ∈ J,
        (Y p (b, hs p b)).2 = deriv (hs p) b * (Y p (b, hs p b)).1 ∧
        (Y p (hu p b, b)).1 = deriv (hu p) b * (Y p (hu p b, b)).2) ∧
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
        ∀ᶠ t in 𝓝 0, γ t ∈ B ∧ (γ t).2 ∈ J ∧ (γ t).1 = hu p (γ t).2) ∧
      (∀ K : Set (Q × ℝ), IsCompact K → K ⊆ V ×ˢ J → ∀ n : ℕ,
        ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K,
          ‖iteratedFDeriv ℝ n (fun z : Q × ℝ ↦ hs z.1 z.2) z‖ ≤ M ∧
          ‖iteratedFDeriv ℝ n (fun z : Q × ℝ ↦ hu z.1 z.2) z‖ ≤ M) := by
  obtain ⟨V, m, r, R, hV, hpV, hVU, hm, hr, hrates', htube, hR, hagree,
    hjet, hlip, hbounds⟩ :=
    uniformSaddleCutoff U hU p₀ hp₀ Ω hΩ hzero_mem mu lam hmu hlam hrates N hN hNzero hNderiv
  obtain ⟨hs, hu, hhs, hhu, hzero, hball, hsorbit, huorbit, hsconf, huconf, hsinv, huinv⟩ :=
    cutoffInvariantGraphs V hV m r hm hr mu lam (hmu.mono hVU) (hlam.mono hVU)
      hrates' N R hR hagree hjet hlip hbounds
  let Y : Q → (ℝ × ℝ) → (ℝ × ℝ) :=
    fun p z ↦ (-mu p * z.1, lam p * z.2) + N p z
  have hdomain : IsOpen (V ×ˢ Ioo (-(r / 4)) (r / 4)) := hV.prod isOpen_Ioo
  refine ⟨V, r / 4, r, m / 2, 2, hs, hu, hV, hpV, hVU, by positivity, hr,
    by positivity, by norm_num, by linarith, ?_, htube, hhs, hhu, hzero, hball, ?_,
    hsorbit, huorbit, hsconf, huconf, hsinv, huinv, ?_⟩
  · intro p hp
    constructor <;> linarith [(hrates' p hp).1, (hrates' p hp).2]
  · intro p hp b hb
    constructor
    · obtain ⟨ε, γ, hε, hγ0, hγode, _, _⟩ := hsorbit p hp b hb
      have hγat : IsIntegralCurveAt γ (fun _ ↦ Y p) 0 := by
        filter_upwards [Ioi_mem_nhds (show -ε < 0 by linarith)] with t ht
        exact (hγode t ht).2
      have heq : (fun t ↦ (γ t).2) =ᶠ[𝓝 0] (fun t ↦ hs p (γ t).1) :=
        (hsinv p hp b hb γ hγ0 hγat).mono (fun _ ht ↦ ht.2.2)
      have hdhs : DifferentiableAt ℝ (hs p) b :=
        ((hhs.contDiffAt (hdomain.mem_nhds ⟨hp, hb⟩)).comp b
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hγder := hγat.hasDerivAt
      have hdfst : HasDerivAt (fun t ↦ (γ t).1) (Y p (γ 0)).1 0 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγder
      have hdsnd : HasDerivAt (fun t ↦ (γ t).2) (Y p (γ 0)).2 0 :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγder
      have hdhs' : HasDerivAt (hs p) (deriv (hs p) b) (γ 0).1 := by
        simpa only [hγ0] using hdhs.hasDerivAt
      have hcomp := (hdhs'.comp 0 hdfst).congr_of_eventuallyEq heq
      simpa only [hγ0] using hdsnd.unique hcomp
    · obtain ⟨ε, γ, hε, hγ0, hγode, _, _⟩ := huorbit p hp b hb
      have hγat : IsIntegralCurveAt γ (fun _ ↦ Y p) 0 := by
        filter_upwards [Iio_mem_nhds hε] with t ht
        exact (hγode t ht).2
      have heq : (fun t ↦ (γ t).1) =ᶠ[𝓝 0] (fun t ↦ hu p (γ t).2) :=
        (huinv p hp b hb γ hγ0 hγat).mono (fun _ ht ↦ ht.2.2)
      have hdhu : DifferentiableAt ℝ (hu p) b :=
        ((hhu.contDiffAt (hdomain.mem_nhds ⟨hp, hb⟩)).comp b
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hγder := hγat.hasDerivAt
      have hdfst : HasDerivAt (fun t ↦ (γ t).1) (Y p (γ 0)).1 0 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγder
      have hdsnd : HasDerivAt (fun t ↦ (γ t).2) (Y p (γ 0)).2 0 :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγder
      have hdhu' : HasDerivAt (hu p) (deriv (hu p) b) (γ 0).2 := by
        simpa only [hγ0] using hdhu.hasDerivAt
      have hcomp := (hdhu'.comp 0 hdsnd).congr_of_eventuallyEq heq
      simpa only [hγ0] using hdfst.unique hcomp
  · intro K hK hKsub n
    have hcs : ContinuousOn (iteratedFDeriv ℝ n (fun z : Q × ℝ ↦ hs z.1 z.2)) K := by
      intro z hz
      exact ((hhs.contDiffAt (hdomain.mem_nhds (hKsub hz))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    have hcu : ContinuousOn (iteratedFDeriv ℝ n (fun z : Q × ℝ ↦ hu z.1 z.2)) K := by
      intro z hz
      exact ((hhu.contDiffAt (hdomain.mem_nhds (hKsub hz))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨Ms, hsM⟩ := hK.exists_bound_of_continuousOn hcs
    obtain ⟨Mu, huM⟩ := hK.exists_bound_of_continuousOn hcu
    refine ⟨max 0 (max Ms Mu), le_max_left _ _, fun z hz ↦ ⟨?_, ?_⟩⟩
    · exact (hsM z hz).trans ((le_max_left Ms Mu).trans (le_max_right _ _))
    · exact (huM z hz).trans ((le_max_right Ms Mu).trans (le_max_right _ _))

end Hilbert16
