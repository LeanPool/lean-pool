/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Paper.FactorizedDulacAssembly
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The corrected forward Dulac passage

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, Lemma 2.3,
lines 257–274; authorized correction and uniform estimates in `coord/PROOF_ROUTE.md`,
Section 2, items 4–5. This is the statement interface for DAG node `G09_ForwardDulac`.

The incoming section is `(u₀,t)` and the outgoing section is `(D(t),v₀)`. The exponent is
`μ / λ`. Charts are conclusions, and passage maps are linked to actual solutions of the
original vector field. Neither straightening nor the asymptotic estimate is an input.
The regular-section clause applies to smooth local coordinate changes supplied by
`G09E_RegularSectionTransport`, retaining the outgoing separatrix displacement.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.ForwardDulac

/-- A smooth saddle family on an open domain, as in G09 and G09A. The spectral condition
uses an arbitrary pointwise linear equivalence: a smooth eigenbasis is not assumed.
Parameters are finite-dimensional, and the moving equilibrium and its two rates are smooth.
For a smooth planar field with a smooth equilibrium family and a hyperbolic saddle at the
base parameter, these rate functions are obtained locally from the two simple eigenvalues. -/
structure SmoothSaddleFamily (m : ℕ) where
  /-- Parameter set on which the construction and its identities hold. -/
  parameters : Set (Fin m → ℝ)
  parameters_open : IsOpen parameters
  /-- Reference parameter for the family. -/
  base : Fin m → ℝ
  base_mem : base ∈ parameters
  /-- State or product domain used by the local construction. -/
  domain : Set ((Fin m → ℝ) × (ℝ × ℝ))
  domain_open : IsOpen domain
  /-- Vector field defining the trajectories of the construction. -/
  field : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ)
  field_smooth : ContDiffOn ℝ ∞ (fun z ↦ field z.1 z.2) domain
  /-- Saddle equilibrium as a function of the parameter. -/
  equilibrium : (Fin m → ℝ) → (ℝ × ℝ)
  equilibrium_smooth : ContDiffOn ℝ ∞ equilibrium parameters
  equilibrium_mem : ∀ p ∈ parameters, (p, equilibrium p) ∈ domain
  equilibrium_zero : ∀ p ∈ parameters, field p (equilibrium p) = 0
  /-- Magnitude of the stable eigenvalue at each saddle. -/
  mu : (Fin m → ℝ) → ℝ
  /-- Positive unstable eigenvalue at each saddle. -/
  lam : (Fin m → ℝ) → ℝ
  mu_smooth : ContDiffOn ℝ ∞ mu parameters
  lam_smooth : ContDiffOn ℝ ∞ lam parameters
  mu_pos : ∀ p ∈ parameters, 0 < mu p
  lam_pos : ∀ p ∈ parameters, 0 < lam p
  linearization : ∀ p ∈ parameters, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
    ∀ z : ℝ × ℝ,
      fderiv ℝ (field p) (equilibrium p) (L z) = L (-mu p * z.1, lam p * z.2)

/-- Uniform local separatrix charts in G09A, including smooth inverses and the actual
conjugacy equation. The first axis is stable and the second unstable. The positive
`speed` bounds imply monotonicity in the chosen interior quadrant. -/
structure SaddleCharts {m : ℕ} (F : SmoothSaddleFamily m) (P : Set (Fin m → ℝ)) where
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Local homeomorphism from saddle coordinates to physical coordinates. -/
  chart : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  source_contains : ∀ p ∈ P,
    Ioo (-radius) radius ×ˢ Ioo (-radius) radius ⊆ (chart p).source
  origin : ∀ p ∈ P, chart p 0 = F.equilibrium p
  image_in_domain : ∀ p ∈ P, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
    (p, chart p z) ∈ F.domain
  chart_smooth : ContDiffOn ℝ ∞ (fun z ↦ chart z.1 z.2)
    (P ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius))
  inverse_smooth : ContDiffOn ℝ ∞ (fun z : (Fin m → ℝ) × (ℝ × ℝ) ↦ (chart z.1).symm z.2)
    {z | z.1 ∈ P ∧ z.2 ∈ chart z.1 '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)}
  /-- Nonlinear correction in the stable component of the saddle field. -/
  f : (Fin m → ℝ) → (ℝ × ℝ) → ℝ
  /-- Nonlinear correction in the unstable component of the saddle field. -/
  g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ
  f_smooth : ContDiffOn ℝ ∞ (fun z ↦ f z.1 z.2)
    (P ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius))
  g_smooth : ContDiffOn ℝ ∞ (fun z ↦ g z.1 z.2)
    (P ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius))
  f_zero : ∀ p ∈ P, f p 0 = 0
  g_zero : ∀ p ∈ P, g p 0 = 0
  /-- Positive scalar speed used to parameterize the local field. -/
  speed : ℝ
  speed_pos : 0 < speed
  stable_bound : ∀ p ∈ P, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
    speed ≤ F.mu p - f p z
  unstable_bound : ∀ p ∈ P, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
    speed ≤ F.lam p + g p z
  conjugacy : ∀ p ∈ P, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
    fderiv ℝ (chart p) z (z.1 * (-F.mu p + f p z), z.2 * (F.lam p + g p z)) =
      F.field p (chart p z)

/-- A genuine finite forward passage, in the corrected direction of Lemma 2.3.
The path remains below the outgoing section until the exit time. Both the chart ODE
and the original vector-field ODE are recorded, so a scalar asymptotic expression alone
cannot constitute a passage. Sources: G09 steps 1 and 4, and G09D. -/
def IsForwardPassage {m : ℕ} {F : SmoothSaddleFamily m} {P : Set (Fin m → ℝ)}
    (H : SaddleCharts F P) (p : Fin m → ℝ) (u₀ v₀ t d T : ℝ)
    (path : ℝ → ℝ × ℝ) : Prop :=
  0 < T ∧ path 0 = (u₀, t) ∧ path T = (d, v₀) ∧ 0 < d ∧ d < u₀ ∧
    (∀ s ∈ Ico 0 T, 0 < (path s).1 ∧ (path s).1 ≤ u₀ ∧
      0 < (path s).2 ∧ (path s).2 < v₀) ∧
    (∀ s ∈ Icc 0 T, HasDerivAt path
      ((path s).1 * (-F.mu p + H.f p (path s)),
        (path s).2 * (F.lam p + H.g p (path s))) s) ∧
    (∀ s ∈ Icc 0 T, HasDerivAt (fun a ↦ H.chart p (path a))
      (F.field p (H.chart p (path s))) s)

/-- The parameter-uniform weighted C¹ expansion in G09. Derivatives are required only
for positive inputs; no differentiability at zero is imposed. The two-parameter limit
records exactly the coefficient stability needed when comparing `(q,τ)` with `(0,τ)`.
Source: G09 steps 5–7 and `coord/PROOF_ROUTE.md`, Section 2, items 4–5. -/
structure HasWeightedExpansion {m : ℕ} (P : Set (Fin m → ℝ))
    (nu delta coeff : (Fin m → ℝ) → ℝ) (R : (Fin m → ℝ) → ℝ → ℝ)
    (t₀ eta K : ℝ) : Prop where
  t₀_pos : 0 < t₀
  eta_pos : 0 < eta
  K_pos : 0 < K
  delta_continuous : ContinuousOn delta P
  coeff_continuous : ContinuousOn coeff P
  coeff_pos : ∀ p ∈ P, 0 < coeff p
  map_differentiable : ∀ p ∈ P, DifferentiableOn ℝ (R p) (Ioo 0 t₀)
  map_continuous : ContinuousOn (fun z ↦ R z.1 z.2) (P ×ˢ Ioo 0 t₀)
  derivative_continuous : ContinuousOn (fun z ↦ deriv (R z.1) z.2) (P ×ˢ Ioo 0 t₀)
  remainder : ∃ e : (Fin m → ℝ) → ℝ → ℝ,
    (∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 t₀)) ∧
    ContinuousOn (fun z ↦ e z.1 z.2) (P ×ˢ Ioo 0 t₀) ∧
    ContinuousOn (fun z ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 t₀) ∧
    (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, R p t = delta p + coeff p * t ^ nu p * (1 + e p t)) ∧
    (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, |e p t| + t * |deriv (e p) t| ≤ K * t ^ eta)
  coefficient_ratio : ∀ p₀ ∈ P,
    Tendsto (fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ coeff z.1 / coeff z.2)
      (𝓝[P ×ˢ P] (p₀, p₀)) (𝓝 1)

/-- Positively oriented regular section coordinate changes, supplied by G09E using
smooth ODE dependence and the transverse hitting-time theorem. Centering the incoming
coordinate at the moving stable separatrix is explicit; the outgoing value at zero is
unrestricted and is the separatrix displacement. Source: G09 step 6 and G09E. -/
structure RegularSectionChanges {m : ℕ} (P : Set (Fin m → ℝ)) where
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : (Fin m → ℝ) → ℝ → ℝ
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : (Fin m → ℝ) → ℝ → ℝ
  incoming_smooth : ContDiffOn ℝ ∞ (fun z ↦ incoming z.1 z.2)
    (P ×ˢ Ioo (-radius) radius)
  outgoing_smooth : ContDiffOn ℝ ∞ (fun z ↦ outgoing z.1 z.2)
    (P ×ˢ Ioo (-radius) radius)
  incoming_zero : ∀ p ∈ P, incoming p 0 = 0
  incoming_deriv_pos : ∀ p ∈ P, 0 < deriv (incoming p) 0
  outgoing_deriv_pos : ∀ p ∈ P, 0 < deriv (outgoing p) 0

/-- The full local conclusion of G09: actual unique corner passages, their uniform
expansion, and transport to any regular pair of oriented section coordinates.
The common lower ratio bound permits resonances and ratios below one. Source: G09's
precise statement and proof steps 1–7; no return-map or limit-cycle conclusion is assumed. -/
structure ForwardDulacData {m : ℕ} (F : SmoothSaddleFamily m) (P : Set (Fin m → ℝ)) where
  /-- Local charts in which the corner passage is defined. -/
  charts : SaddleCharts F P
  /-- Stable-coordinate cut on the incoming face. -/
  u₀ : ℝ
  /-- Unstable-coordinate cut on the outgoing face. -/
  v₀ : ℝ
  /-- Initial time or threshold for the estimates below. -/
  t₀ : ℝ
  u₀_pos : 0 < u₀
  v₀_pos : 0 < v₀
  u₀_lt : u₀ < charts.radius
  v₀_lt : v₀ < charts.radius
  t₀_lt : t₀ < v₀
  /-- Uniform lower bound for the saddle-rate ratio. -/
  nuMin : ℝ
  nu_min_pos : 0 < nuMin
  ratio_bound : ∀ p ∈ P, nuMin ≤ F.mu p / F.lam p
  /-- Exponent controlling the size of the remainder term. -/
  eta : ℝ
  eta_lt_one : eta < 1
  eta_lt_ratio : eta < nuMin
  /-- Quantitative bound used by the accompanying estimates. -/
  K : ℝ
  /-- Coefficient in the normalized passage estimate. -/
  coeff : (Fin m → ℝ) → ℝ
  /-- Return or transition map in the chosen section coordinates. -/
  passage : (Fin m → ℝ) → ℝ → ℝ
  expansion : HasWeightedExpansion P (fun p ↦ F.mu p / F.lam p) (fun _ ↦ 0)
    coeff passage t₀ eta K
  actual_passage : ∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, ∃ T path,
    IsForwardPassage charts p u₀ v₀ t (passage p t) T path ∧
    ∀ T' path' d', IsForwardPassage charts p u₀ v₀ t d' T' path' →
      T' = T ∧ d' = passage p t ∧ ∀ s ∈ Icc 0 T, path' s = path s
  regular_transport : ∀ S : RegularSectionChanges P, ∃ t₁ K₁ : ℝ,
    t₁ ≤ t₀ ∧ t₁ < S.radius ∧
    (∀ p ∈ P, ∀ t ∈ Ioo 0 t₁, S.incoming p t ∈ Ioo 0 t₀ ∧
      passage p (S.incoming p t) ∈ Ioo 0 S.radius) ∧
    HasWeightedExpansion P (fun p ↦ F.mu p / F.lam p) (fun p ↦ S.outgoing p 0)
      (fun p ↦ deriv (S.outgoing p) 0 * coeff p *
        (deriv (S.incoming p) 0) ^ (F.mu p / F.lam p))
      (fun p t ↦ S.outgoing p (passage p (S.incoming p t))) t₁ eta K₁

/-- Corrected parameter-uniform forward Dulac theorem, including regular section transport.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, Lemma 2.3,
lines 257–274, corrected by `coord/PROOF_ROUTE.md`, Section 2, items 4–5.
DAG node: `G09_ForwardDulac`; proof inputs: G09A, G09B, G09C, G09D and G09E.

Proof: Apply G09A to straighten the stable and unstable separatrices smoothly in the
parameters on a neighborhood of the base point. Restrict to a positive-radius closed
parameter ball contained in that neighborhood. In a common small coordinate rectangle,
the pulled-back field is `(u*(-μ+f), v*(λ+g))`, where f and g vanish at the origin.
Compactness and continuity give a common positive lower bound for μ-f and λ+g,
and positive lower and finite upper bounds ν_* and ν^* for ν=μ/λ. Smooth inverse charts
give the conjugacy equation and will carry the coordinate solutions back to the field.

Set A=(μ-f)/(λ+g). G09B constructs axis coordinates U=Φ(u), V=Ψ(v), tangent to
the identity, with logarithmic derivatives ν/A(u,0) and A(0,v)/ν. Their orbit equation
is d log U/d log V=-ν+E(U,V), with |E|+|U E_U|≤MUV. Select 0<η<c<ν_* and η<1,
and shrink so ν-E≥c. Choose fixed u₀,v₀ inside this rectangle. Put U₀=Φ(u₀),
V₀=Ψ(v₀), x=U/U₀, y=V/V₀ and s=Ψ(t)/V₀. Compactness bounds both positive
scale factors above and away from zero; the rescaled E has the same mixed bounds.

G09C gives a unique positive solution x(y;s) starting at x(s;s)=1, through y=1,
with x(y;s)≤(s/y)^c and x(1;s)=s^ν exp(I(s)). Indeed
I(s)=∫_s^1 E(x(y;s),y)dy/y, and ∫_s^1 x(y;s)dy≤s^η/(1-η).
For Z=s∂_s log x the moving initial condition gives Z(s)=ν-E(1,s) and
Z'=(x E_x/y)Z. The same integral bound uniformly bounds Z. Differentiation gives
s I'(s)=-E(1,s)+∫_s^1 E_x x Z dy/y, whence |I|+|s I'|≤C s^η.
Thus exp(I)-1 satisfies the same weighted estimate. G09D supplies all the smooth
dependence and differentiation for s>0. Reintroduce physical time by integrating
1/(v*(λ+g)) on the positive v interval. Its integral is finite for each t>0.
ODE uniqueness and strict increase of v give the first exit and its uniqueness.
The conjugacy and the chain rule yield the original-field solution.

Undo the coordinates:
D(t)=Φ⁻¹(U₀*(Ψ(t)/V₀)^ν*exp(I(Ψ(t)/V₀))). Uniform Taylor estimates give
Ψ(t)=t*(1+O(t)) and Φ⁻¹(z)=z*(1+O(z)), with the same orders after weighted
differentiation. Since z=O(t^ν_*) and |t z'|=O(z), the coefficient is
C(p)=U₀*V₀^(-ν)>0, and the remainder and its weighted derivative are O(t^η).
The coefficient is continuous; G09D and the smooth charts give joint continuity
of D and its t derivative at positive t. Restrict t₀ below v₀ as necessary.

For regular section changes, G09E gives h(t)=a*t*(1+O(t)) and
j(z)=Δ+b*z*(1+O(z)), with a,b>0 and uniform weighted derivative estimates.
Smoothness on the compact parameter ball gives common Taylor constants and positive
lower bounds for a,b. Restrict t₁ so h(t) lies in (0,t₀) and D(h(t)) in the outgoing
coordinate domain. Substituting and applying the chain rule gives coefficient
κ=b*C*a^ν, offset Δ=j(0), and the same exponent η because η<min(1,ν_*).
For every base p in the closed ball, continuity and positivity of C or κ show
that coeff(p₁)/coeff(p₂) tends to one when both parameters tend to p within the ball.
This includes the comparison (q,τ) versus (0,τ) used in the host calibration.

Edge checks: for the linear field (-2u,v), D(t)=u₀*(t/v₀)^2. For 0<ν<1,
D' may diverge at zero, which is excluded from every differentiability domain.
Ratios ν=1 and other resonances are allowed: choose η strictly below both 1 and ν_*.
The outgoing offset may be nonzero; the incoming coordinate is centered at the moving
separatrix. A zero-dimensional parameter space is allowed and still has a nonempty ball.
-/
theorem forward_dulac {m : ℕ} (F : SmoothSaddleFamily m) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall F.base r ⊆ F.parameters ∧
      Nonempty (ForwardDulacData F (Metric.closedBall F.base r)) := by
  obtain ⟨L, hL⟩ := F.linearization F.base F.base_mem
  obtain ⟨V, r, radius, c, mu, lam, H, f, g, hV, hbase, hVU, hr, hPV,
    hradius, hc, hmu, hlam, hrates, hcharts, himage, hH, hHinv, hf, hg,
    hzero, hspeed, hconj, hlin, hunique, hrest⟩ :=
    Hilbert16.parameter_saddle_charts F.parameters F.parameters_open F.base F.base_mem
      F.domain F.domain_open F.field F.field_smooth F.equilibrium F.equilibrium_smooth
      F.equilibrium_mem F.equilibrium_zero
      ⟨F.mu F.base, F.lam F.base, F.mu_pos F.base F.base_mem,
        F.lam_pos F.base F.base_mem, L, hL⟩
  have rates_eq (p : Fin m → ℝ) (hp : p ∈ V) :
      F.mu p = mu p ∧ F.lam p = lam p := by
    obtain ⟨L', hL'⟩ := F.linearization p (hVU hp)
    exact hunique p hp (F.mu p) (F.lam p) (F.mu_pos p (hVU hp))
      (F.lam_pos p (hVU hp)) L' hL'
  have speed' : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      c ≤ F.mu p - f p z ∧ c ≤ F.lam p + g p z := by
    intro p hp z hz
    rw [(rates_eq p hp).1, (rates_eq p hp).2]
    exact hspeed p hp z hz
  have conj' : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      fderiv ℝ (H p) z (z.1 * (-F.mu p + f p z), z.2 * (F.lam p + g p z)) =
        F.field p (H p z) := by
    intro p hp z hz
    rw [(rates_eq p hp).1, (rates_eq p hp).2]
    exact hconj p hp z hz
  let charts : SaddleCharts F (Metric.closedBall F.base r) := {
    radius := radius
    radius_pos := hradius
    chart := H
    source_contains := fun p hp ↦ (hcharts p (hPV hp)).1
    origin := fun p hp ↦ (hcharts p (hPV hp)).2
    image_in_domain := fun p hp ↦ himage p (hPV hp)
    chart_smooth := hH.mono (Set.prod_mono hPV Subset.rfl)
    inverse_smooth := hHinv.mono (fun z hz ↦ ⟨hPV hz.1, hz.2⟩)
    f := f
    g := g
    f_smooth := hf.mono (Set.prod_mono hPV Subset.rfl)
    g_smooth := hg.mono (Set.prod_mono hPV Subset.rfl)
    f_zero := fun p hp ↦ (hzero p (hPV hp)).1
    g_zero := fun p hp ↦ (hzero p (hPV hp)).2
    speed := c
    speed_pos := hc
    stable_bound := fun p hp z hz ↦ (speed' p (hPV hp) z hz).1
    unstable_bound := fun p hp z hz ↦ (speed' p (hPV hp) z hz).2
    conjugacy := fun p hp ↦ conj' p (hPV hp) }
  obtain ⟨u₀, v₀, t₀, nu_min, eta, K, coeff, passage,
    hu₀, hv₀, hu₀_lt, hv₀_lt, ht₀_lt, hnu_min, hratio, heta_one, heta_ratio,
    hexp, hactual, htransport⟩ :=
    Hilbert16.factorized_forward_dulac V (Metric.closedBall F.base r)
      hV (isCompact_closedBall _ _) hPV radius c hradius hc F.mu F.lam
      (F.mu_smooth.mono hVU) (F.lam_smooth.mono hVU)
      (fun p hp ↦ ⟨F.mu_pos p (hVU hp), F.lam_pos p (hVU hp)⟩)
      H f g F.domain F.domain_open F.field F.field_smooth
      (fun p hp ↦ (hcharts p hp).1) himage hH hHinv hf hg hzero speed' conj'
  refine ⟨r, hr, hPV.trans hVU, ⟨{
    charts := charts
    u₀ := u₀
    v₀ := v₀
    t₀ := t₀
    u₀_pos := hu₀
    v₀_pos := hv₀
    u₀_lt := hu₀_lt
    v₀_lt := hv₀_lt
    t₀_lt := ht₀_lt
    nuMin := nu_min
    nu_min_pos := hnu_min
    ratio_bound := hratio
    eta := eta
    eta_lt_one := heta_one
    eta_lt_ratio := heta_ratio
    K := K
    coeff := coeff
    passage := passage
    expansion := ?_
    actual_passage := hactual
    regular_transport := ?_ }⟩⟩
  · rcases hexp with ⟨ht, he, hK, hd, hC, hCp, hdiff, hcont, hdcont, herr, hrat⟩
    exact ⟨ht, he, hK, hd, hC, hCp, hdiff, hcont, hdcont, herr, hrat⟩
  · intro S
    obtain ⟨t₁, K₁, ht₁, hR, hdomain, hE⟩ :=
      htransport S.radius S.incoming S.outgoing S.radius_pos S.incoming_smooth
        S.outgoing_smooth S.incoming_zero S.incoming_deriv_pos S.outgoing_deriv_pos
    refine ⟨t₁, K₁, ht₁, hR, hdomain, ?_⟩
    rcases hE with ⟨ht, he, hK, hd, hC, hCp, hdiff, hcont, hdcont, herr, hrat⟩
    exact ⟨ht, he, hK, hd, hC, hCp, hdiff, hcont, hdcont, herr, hrat⟩

end Hilbert16.ForwardDulac
