/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.CompatiblePassageLocalConstruction
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedPassageFirstReturn

/-!
# Analytic passages with local uniqueness and pointwise first hits

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2, items 4–5.
This is the geometric part of compatiblePassageRefinement. It does not assert
openness of a whole-circuit input domain or regularity of a composed flight sum.
Those finite-composition facts are proved separately from smooth local maps.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostCyclicPassage
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped ContDiff

/-- Construct one analytic passage system with local output uniqueness and
pointwise first-return trajectories for its admissible prefixes.

Source: manuscript §2.4, lines 253–280; corrected forward direction in
PROOF_ROUTE Section 2, items 4–5. DAG: G11_CompatiblePassagePointwise.
This is a remaining geometric obligation, not a hypothesis of the host theorem.

Proof:
1. Apply G11B_SeparatedCyclicNeighborhoods to D₀, hhits and hinward. Retain
its restrictions, charts, regular tubes, corner supports and actual passages on
a common positive strip. Retain the larger closed patch of the initial section,
including its negative side. All old section functions and branch coordinates
are unchanged on the smaller parameter neighborhood.

2. Use G09A_ParameterSaddleCharts and G09E_LocalPassage on these same supports.
The incoming scalar map vanishes at the stable branch, and the outgoing scalar
map takes zero to the unstable branch's stable-centered coordinate, gap D.
Branch uniqueness identifies these hits with the supplied LocalData. Inward
orientation gives positive incoming and outgoing scalar derivatives. Restrict
the parameter domain to preserve their signs and |tau|<ratioRadius d. Parameter
restrictions keep physical sections fixed once the separation has been chosen.

3. Compose the incoming regular path, the corrected G09_ForwardDulac corner
path, and the outgoing regular path for the original field. G09D smooth ODE
dependence and the transverse hitting theorem give joint smooth passage and
flight on the positive input domain. To compare any other contained transition,
apply ODE uniqueness along the common initial segment. In the regular tubes the
clock increases at speed one, and within the chosen positive saddle sector the
stable coordinate decreases and the unstable coordinate increases strictly.
Thus each prescribed cut is crossed at most once and the final section is the
unique time-zero slice of the outgoing tube. Continue equality to the exit;
injectivity of the section chart gives the displayed output equality. This
argument is local to a single transition, even if no full circuit is possible.
Shrink uniformly over a compact parameter neighborhood and the finitely many
corners to obtain R.domain = D.parameters times (0,epsilon). This does not
bound saddle flight times at zero and does not constrain final outputs to be
positive or in the input strip.

4. Apply G09E_RegularSectionTransport to that very composition, not to an
independently selected existential passage. The leading coefficient is
b*C_corner*a^nu, continuous and positive, and the translation is exactly gap D.
Choose a positive closed parameter ball P inside the construction domain.
Compactness gives uniform bounds for the regular coordinate derivatives and
positive ratios. Finite minima of the radii and exponents and a finite maximum
of the constants give tStar,C,eta, with tStar<min(epsilon,1) and eta below one
and every ratio on P. Reducing an exponent preserves the remainder bound for
t<1. The error is C1 on positive inputs by its quotient formula. Local equality
of passage functions identifies their derivatives, so the estimates hold for R.

5. For each admissible input, R.realizes supplies the finite matching chain.
Separated middle supports and seams avoid the entire larger initial-section
patch. On the first regular leg the flow clock is positive after departure;
on the last it is negative before arrival. The tube section identity excludes
every other point of the retained physical section, including negative
coordinates. G11C_PassageChainFirstHit pastes the closed trajectories, using
G09D uniqueness at seams to obtain the ODE on the whole closed time interval.
The duration is the sum of positive flights and is positive since 4*s^2+2>0.
Its endpoint is the last prefix, oneTurn R. Avoidance on each open leg and at
each seam gives the displayed pointwise IsFirstReturn. No regularity of a
choice of these full paths, and no nonempty whole-circuit domain, is claimed.

Edge cases: variable last ratio, ratios below one and resonance are allowed;
negative gaps and outputs are allowed. Neither the parameter restriction nor
shortened radii change the supplied section parametrizations or coordinates.
-/
theorem compatiblePassagePointwise {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D) (R : TransitionMaps D N)
      (r ε tStar C η : ℝ) (κ : Edge s → Parameters s → ℝ)
      (error : Edge s → Parameters s → ℝ → ℝ),
      let P := Metric.closedBall (0 : Parameters s) r
      D.parameters ⊆ D₀.parameters ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < r ∧ P ⊆ D.parameters ∧ IsCompact P ∧
      (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
        0 < ε ∧ 0 < tStar ∧ tStar < ε ∧ tStar < 1 ∧
        0 < C ∧ 0 < η ∧ η < 1 ∧
        (∀ p ∈ P, ∀ k, η < perturbedRatio d p.2 k) ∧
        (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
        (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
            (R.domain k) ∧
          ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2) (R.domain k)) ∧
        (∀ k, ContinuousOn (κ k) D.parameters ∧ ∀ p ∈ D.parameters, 0 < κ k p) ∧
        (∀ k, ∀ p ∈ P, ContDiffOn ℝ 1 (error k p) (Ioo 0 tStar) ∧
          ∀ t ∈ Ioo 0 tStar,
            R.passage k p t = gap D p k +
              κ k p * t ^ perturbedRatio d p.2 k * (1 + error k p t) ∧
            |error k p t| + t * |deriv (error k p) t| ≤ C * t ^ η) ∧
        (∀ p ∈ D.parameters, ∀ k x y duration path,
          IsTransition D N p k x y duration path → x ∈ Ioo 0 ε →
          y = R.passage k p x) ∧
        (∀ p x, IsAdmissible R p x → ∃ path : ℝ → Plane,
          IsFirstReturn D p (last s) x (oneTurn R p x)
            (chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) path) := by
  obtain ⟨D, N, R, r, ε, tStar, C, η, κ, error, h⟩ :=
    compatiblePassageLocalConstruction d T hT D₀ hhits hinward
  dsimp only at h
  rcases h with ⟨hsub, hsections, hr, hP, hcompact, hratio, hε, ht, htε, htone,
    hC, hη, hηone, hηratio, hdom, hsmooth, hκ, hexpansion, hunique,
    hcorner, hincoming, houtgoing, hdepart, harrive⟩
  refine ⟨D, N, R, r, ε, tStar, C, η, κ, error, hsub, hsections, hr, hP, hcompact,
    hratio, hε, ht, htε, htone, hC, hη, hηone, hηratio, hdom, hsmooth, hκ,
    hexpansion, hunique, ?_⟩
  exact separatedPassageFirstReturn D N R hcorner hincoming houtgoing hdepart harrive

end Hilbert16.HostCyclicPassage
