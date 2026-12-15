/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Analysis.WeightedComposition

/-!
# Regular section transport and weighted Dulac expansions

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G09E_RegularSectionTransport`.
The geometric and scalar clauses are independent and are combined in the final theorem.
The first constructs actual local passages; the second transports the corrected forward
power expansion through any already supplied coordinate changes, including inverse charts.
No global return or saddle passage theorem is assumed here.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.RegularSectionTransport

/-- Input for the regular-orbit clause of G09E. The field is only required to be smooth
on its open domain. The two moving sections are embedded on a common scalar interval,
and their tangents are transverse at the reference endpoints. The reference solution is
regular on the whole finite segment. Source: G09E, geometric clause and proof step 1. -/
structure RegularOrbitData (m : ℕ) where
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
  /-- Time from the reference input to the reference output. -/
  duration : ℝ
  duration_pos : 0 < duration
  /-- Reference trajectory around which the local construction is made. -/
  reference : ℝ → ℝ × ℝ
  reference_ode : ∀ t ∈ Icc 0 duration,
    HasDerivAt reference (field base (reference t)) t
  reference_mem : ∀ t ∈ Icc 0 duration, (base, reference t) ∈ domain
  reference_regular : ∀ t ∈ Icc 0 duration, field base (reference t) ≠ 0
  /-- Radius of the domain of the section coordinate. -/
  sectionRadius : ℝ
  sectionRadius_pos : 0 < sectionRadius
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : (Fin m → ℝ) → ℝ → ℝ × ℝ
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : (Fin m → ℝ) → ℝ → ℝ × ℝ
  incoming_smooth : ContDiffOn ℝ ∞ (fun z ↦ incoming z.1 z.2)
    (parameters ×ˢ Ioo (-sectionRadius) sectionRadius)
  outgoing_smooth : ContDiffOn ℝ ∞ (fun z ↦ outgoing z.1 z.2)
    (parameters ×ˢ Ioo (-sectionRadius) sectionRadius)
  incoming_injective : ∀ p ∈ parameters,
    InjOn (incoming p) (Ioo (-sectionRadius) sectionRadius)
  outgoing_injective : ∀ p ∈ parameters,
    InjOn (outgoing p) (Ioo (-sectionRadius) sectionRadius)
  incoming_mem : ∀ p ∈ parameters, ∀ x ∈ Ioo (-sectionRadius) sectionRadius,
    (p, incoming p x) ∈ domain
  outgoing_mem : ∀ p ∈ parameters, ∀ y ∈ Ioo (-sectionRadius) sectionRadius,
    (p, outgoing p y) ∈ domain
  incoming_base : incoming base 0 = reference 0
  outgoing_base : outgoing base 0 = reference duration
  incoming_transverse :
    (deriv (incoming base) 0).1 * (field base (reference 0)).2 -
      (deriv (incoming base) 0).2 * (field base (reference 0)).1 ≠ 0
  outgoing_transverse :
    (deriv (outgoing base) 0).1 * (field base (reference duration)).2 -
      (deriv (outgoing base) 0).2 * (field base (reference duration)).1 ≠ 0

/-- Actual smooth forward passage and its smooth local inverse in G09E. The inverse
has an open image domain, which is not required to be a parameter-independent rectangle.
`orientation` records the single permitted reversal of a section coordinate; positivity
is not claimed for arbitrary preassigned orientations. `no_earlier_hit` is conditional:
the compact shortened target patch must avoid the reference path before its endpoint.
Source: G09E, geometric clause; G09E_LocalPassage proof plan. -/
structure RegularPassage {m : ℕ} (F : RegularOrbitData m) where
  /-- Parameter set on which the construction and its identities hold. -/
  parameters : Set (Fin m → ℝ)
  parameters_open : IsOpen parameters
  parameters_sub : parameters ⊆ F.parameters
  base_mem : F.base ∈ parameters
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < F.sectionRadius
  /-- Common radius of the signed inverse-coordinate domain. -/
  outputRadius : ℝ
  outputRadius_pos : 0 < outputRadius
  outputRadius_lt : outputRadius < F.sectionRadius
  /-- Open set of parameters and inputs where the passage is defined. -/
  window : ℝ
  window_pos : 0 < window
  window_lt : window < F.duration
  /-- Return or transition map in the chosen section coordinates. -/
  passage : OpenPartialHomeomorph ((Fin m → ℝ) × ℝ) ((Fin m → ℝ) × ℝ)
  source_eq : passage.source = parameters ×ˢ Ioo (-radius) radius
  target_sub : passage.target ⊆ parameters ×ˢ Ioo (-outputRadius) outputRadius
  preserves_parameter : ∀ z ∈ passage.source, (passage z).1 = z.1
  inverse_preserves_parameter : ∀ z ∈ passage.target, (passage.symm z).1 = z.1
  passage_smooth : ContDiffOn ℝ ∞ passage passage.source
  inverse_smooth : ContDiffOn ℝ ∞ passage.symm passage.target
  passage_base : passage (F.base, 0) = (F.base, 0)
  /-- Time along the trajectory between the chosen sections. -/
  flight : (Fin m → ℝ) → ℝ → ℝ
  flight_smooth : ContDiffOn ℝ ∞ (fun z ↦ flight z.1 z.2) passage.source
  flight_base : flight F.base 0 = F.duration
  flight_window : ∀ z ∈ passage.source,
    flight z.1 z.2 ∈ Ioo (F.duration - window) (F.duration + window)
  /-- Set containing the interior of the tracked trajectory segment. -/
  corridor : Set (ℝ × ℝ)
  corridor_compact : IsCompact corridor
  corridor_regular : ∀ p ∈ parameters, ∀ z ∈ corridor,
    (p, z) ∈ F.domain ∧ F.field p z ≠ 0
  /-- Parameterized state along the tracked trajectory. -/
  path : (Fin m → ℝ) → ℝ → ℝ → ℝ × ℝ
  path_smooth : ContDiffOn ℝ ∞ (fun z : ((Fin m → ℝ) × ℝ) × ℝ ↦
    path z.1.1 z.1.2 z.2) (passage.source ×ˢ Icc 0 (F.duration + window))
  path_start : ∀ z ∈ passage.source, path z.1 z.2 0 = F.incoming z.1 z.2
  path_end : ∀ z ∈ passage.source,
    path z.1 z.2 (flight z.1 z.2) = F.outgoing z.1 (passage z).2
  path_ode : ∀ z ∈ passage.source, ∀ t ∈ Icc 0 (F.duration + window),
    HasDerivAt (path z.1 z.2) (F.field z.1 (path z.1 z.2 t)) t
  path_mem : ∀ z ∈ passage.source, ∀ t ∈ Icc 0 (F.duration + window),
    path z.1 z.2 t ∈ corridor
  path_reference : ∀ t ∈ Icc 0 F.duration, path F.base 0 t = F.reference t
  hit_unique : ∀ z ∈ passage.source,
    ∀ t ∈ Ioo (F.duration - window) (F.duration + window),
    ∀ y ∈ Ioo (-outputRadius) outputRadius,
    path z.1 z.2 t = F.outgoing z.1 y → t = flight z.1 z.2 ∧ y = (passage z).2
  /-- Sign determining the orientation of the section coordinate. -/
  orientation : ℝ
  orientation_sign : orientation = 1 ∨ orientation = -1
  oriented_derivative_pos : ∀ z ∈ passage.source,
    0 < orientation * deriv (fun x ↦ (passage (z.1, x)).2) z.2
  inverse_derivative : ∀ z ∈ passage.target,
    deriv (fun y ↦ (passage.symm (z.1, y)).2) z.2 =
      (deriv (fun x ↦ (passage (z.1, x)).2) (passage.symm z).2)⁻¹
  backward_path : ∀ z ∈ passage.target,
    let x := (passage.symm z).2
    let T := flight z.1 x
    ∃ back : ℝ → ℝ × ℝ,
      back 0 = F.outgoing z.1 z.2 ∧ back T = F.incoming z.1 x ∧
      (∀ t ∈ Icc 0 T, back t = path z.1 x (T - t)) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt back (-F.field z.1 (back t)) t) ∧
      (∀ t ∈ Icc 0 T, back t ∈ corridor)
  no_earlier_hit : ∀ r : ℝ, 0 < r → r < F.sectionRadius →
    (∀ t ∈ Ico 0 F.duration, ∀ y ∈ Icc (-r) r,
      F.reference t ≠ F.outgoing F.base y) →
    ∃ (U : Set (Fin m → ℝ)) (d : ℝ), IsOpen U ∧ F.base ∈ U ∧ U ⊆ parameters ∧
      0 < d ∧ d ≤ radius ∧
      ∀ p ∈ U, ∀ x ∈ Ioo (-d) d,
        (passage (p, x)).2 ∈ Ioo (-r) r ∧
        ∀ t ∈ Ico 0 (flight p x), ∀ y ∈ Icc (-r) r,
          path p x t ≠ F.outgoing p y

/-- Scalar C² families on a common strip, with joint continuity of the scalar
derivatives. These hypotheses follow from smooth charts on an open neighborhood of a
compact parameter strip. Source: G09E, analytic clause and proof step 2. -/
structure ScalarC2On {m : ℕ} (P : Set (Fin m → ℝ)) (R : ℝ)
    (f : (Fin m → ℝ) → ℝ → ℝ) : Prop where
  differentiable : ∀ p ∈ P, DifferentiableOn ℝ (f p) (Ioo (-R) R)
  derivative_differentiable : ∀ p ∈ P, DifferentiableOn ℝ (deriv (f p)) (Ioo (-R) R)
  continuous : ContinuousOn (fun z ↦ f z.1 z.2) (P ×ˢ Ioo (-R) R)
  derivative_continuous : ContinuousOn (fun z ↦ deriv (f z.1) z.2) (P ×ˢ Ioo (-R) R)
  second_derivative_continuous : ContinuousOn (fun z ↦ deriv (deriv (f z.1)) z.2)
    (P ×ˢ Ioo (-R) R)

/-- Inputs for weighted scalar transport. No parameter differentiability of the
exponent or the corner remainder is required. Joint continuity of that remainder and
its derivative is used only by the conditional continuity conclusion.
Source: G09E analytic clause; G09E_WeightedComposition. -/
structure TransportData (m : ℕ) where
  /-- Parameter set on which the construction and its identities hold. -/
  parameters : Set (Fin m → ℝ)
  parameters_compact : IsCompact parameters
  /-- Ratio of the two saddle rates, as a function of the parameter. -/
  nu : (Fin m → ℝ) → ℝ
  /-- Coefficient in the normalized passage estimate. -/
  coeff : (Fin m → ℝ) → ℝ
  nu_continuous : ContinuousOn nu parameters
  coeff_continuous : ContinuousOn coeff parameters
  coeff_pos : ∀ p ∈ parameters, 0 < coeff p
  /-- Uniform lower bound for the saddle-rate ratio. -/
  nuMin : ℝ
  /-- Uniform upper bound for the saddle-rate ratio. -/
  nuMax : ℝ
  nu_min_pos : 0 < nuMin
  nu_bounds : ∀ p ∈ parameters, nuMin ≤ nu p ∧ nu p ≤ nuMax
  /-- Initial time or threshold for the estimates below. -/
  t₀ : ℝ
  t₀_pos : 0 < t₀
  /-- Exponent controlling the size of the remainder term. -/
  eta : ℝ
  eta_pos : 0 < eta
  eta_lt_one : eta < 1
  eta_lt_nu : eta < nuMin
  /-- Quantitative bound used by the accompanying estimates. -/
  K : ℝ
  K_nonneg : 0 ≤ K
  /-- Remainder function in the normalized coordinates. -/
  error : (Fin m → ℝ) → ℝ → ℝ
  error_differentiable : ∀ p ∈ parameters, DifferentiableOn ℝ (error p) (Ioo 0 t₀)
  error_bound : ∀ p ∈ parameters, ∀ t ∈ Ioo 0 t₀,
    |error p t| + t * |deriv (error p) t| ≤ K * t ^ eta
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : (Fin m → ℝ) → ℝ → ℝ
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : (Fin m → ℝ) → ℝ → ℝ
  incoming_c2 : ScalarC2On parameters radius incoming
  outgoing_c2 : ScalarC2On parameters radius outgoing
  incoming_zero : ∀ p ∈ parameters, incoming p 0 = 0
  incoming_deriv_pos : ∀ p ∈ parameters, 0 < deriv (incoming p) 0
  outgoing_deriv_pos : ∀ p ∈ parameters, 0 < deriv (outgoing p) 0

/-- The supplied corner expansion, on positive input. Source: G09E analytic clause,
using the corrected forward exponent from PROOF_ROUTE Section 2 item 4. -/
def TransportData.corner {m : ℕ} (A : TransportData m) (p : Fin m → ℝ) (t : ℝ) : ℝ :=
  A.coeff p * t ^ A.nu p * (1 + A.error p t)

/-- The composed section map with its unrestricted outgoing offset.
Source: G09E analytic clause and source §2.4, lines 269–274. -/
def TransportData.transported {m : ℕ} (A : TransportData m)
    (p : Fin m → ℝ) (t : ℝ) : ℝ :=
  A.outgoing p (A.corner p (A.incoming p t))

/-- The exact leading coefficient `b C a^ν`, not an unspecified asymptotic constant.
Source: G09E proof steps 3–4; G09E_WeightedComposition. -/
def TransportData.kappa {m : ℕ} (A : TransportData m) (p : Fin m → ℝ) : ℝ :=
  deriv (A.outgoing p) 0 * A.coeff p * (deriv (A.incoming p) 0) ^ A.nu p

/-- Uniform scalar transport on a common positive interval, with both composition
domains verified and the same weighted-error exponent. The coefficient ratio is a
two-parameter limit. Continuity propagation is conditional on continuity of the supplied
error and derivative; a uniform bound alone does not give this.
Source: G09E analytic clause and proof steps 2–4. -/
structure WeightedTransport {m : ℕ} (A : TransportData m) where
  /-- Smaller threshold on which the estimate applies. -/
  t₁ : ℝ
  t₁_pos : 0 < t₁
  t₁_le : t₁ ≤ A.t₀
  t₁_lt : t₁ < A.radius
  /-- Constant for the restricted remainder estimate. -/
  K₁ : ℝ
  K₁_pos : 0 < K₁
  domain_valid : ∀ p ∈ A.parameters, ∀ t ∈ Ioo 0 t₁,
    A.incoming p t ∈ Ioo 0 A.t₀ ∧ A.corner p (A.incoming p t) ∈ Ioo 0 A.radius
  kappa_pos : ∀ p ∈ A.parameters, 0 < A.kappa p
  kappa_continuous : ContinuousOn A.kappa A.parameters
  delta_continuous : ContinuousOn (fun p ↦ A.outgoing p 0) A.parameters
  coefficient_ratio : ∀ p₀ ∈ A.parameters,
    Tendsto (fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ A.kappa z.1 / A.kappa z.2)
      (𝓝[A.parameters ×ˢ A.parameters] (p₀, p₀)) (𝓝 1)
  /-- Remainder function in the normalized coordinates. -/
  error : (Fin m → ℝ) → ℝ → ℝ
  error_differentiable : ∀ p ∈ A.parameters, DifferentiableOn ℝ (error p) (Ioo 0 t₁)
  expansion : ∀ p ∈ A.parameters, ∀ t ∈ Ioo 0 t₁,
    A.transported p t = A.outgoing p 0 + A.kappa p * t ^ A.nu p * (1 + error p t)
  error_bound : ∀ p ∈ A.parameters, ∀ t ∈ Ioo 0 t₁,
    |error p t| + t * |deriv (error p) t| ≤ K₁ * t ^ A.eta
  map_differentiable : ∀ p ∈ A.parameters,
    DifferentiableOn ℝ (A.transported p) (Ioo 0 t₁)
  continuity :
    ContinuousOn (fun z ↦ A.error z.1 z.2) (A.parameters ×ˢ Ioo 0 A.t₀) →
    ContinuousOn (fun z ↦ deriv (A.error z.1) z.2) (A.parameters ×ˢ Ioo 0 A.t₀) →
    ContinuousOn (fun z ↦ error z.1 z.2) (A.parameters ×ˢ Ioo 0 t₁) ∧
    ContinuousOn (fun z ↦ deriv (error z.1) z.2) (A.parameters ×ˢ Ioo 0 t₁) ∧
    ContinuousOn (fun z ↦ A.transported z.1 z.2) (A.parameters ×ˢ Ioo 0 t₁) ∧
    ContinuousOn (fun z ↦ deriv (A.transported z.1) z.2) (A.parameters ×ˢ Ioo 0 t₁)

/-- Regular passage and transport of a weighted forward Dulac expansion.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: G09E_RegularSectionTransport.
Proof inputs: G09E_LocalPassage, G09E_NormalizedTaylor, G09E_WeightedComposition.

Proof of the geometric clause: apply G09E_LocalPassage to the reference segment and
moving transverse sections. In detail, compactness of the regular reference arc gives
a compact thickening inside the field domain on which the field stays nonzero for all
nearby parameters. Smooth finite-time ODE dependence supplies actual solutions, on a
slightly longer interval, uniformly confined to that corridor. Augment the outgoing
section by a transverse vector and apply the inverse function theorem to obtain a
smooth defining function for it. Applied to the solution, its time derivative at the
reference hit is nonzero. The parameter implicit function theorem therefore supplies
the smooth flight time and unique hit in a fixed time window. Composing with the section
coordinate gives the smooth passage. Apply the same construction to the negative field
and the incoming section. ODE uniqueness and uniqueness in the two hitting windows make
the forward and backward coordinate maps inverse. Restrict the source to a product
neighborhood and use its open image as target. Differentiate the inverse identity to
obtain the reciprocal derivative formula. The derivative never vanishes, so on a smaller
connected neighborhood a single orientation sign makes it positive. The backward path
is the forward path with time replaced by T-t. For the conditional no-earlier-hit clause,
fix a shortened closed target patch avoiding the reference path before the endpoint.
Outside a small final-time neighborhood the two compact sets are separated by positive
distance; continuous dependence preserves this separation. In a transverse exit chart
the defining function along the solution is strictly monotone. Injectivity and compactness
separate the rest of the shortened patch from this chart. Thus no earlier hit occurs
after a further restriction. No first-return conclusion is drawn without this condition.

Proof of the scalar clause: handle an empty parameter set vacuously. Otherwise compactness
gives positive lower and finite upper bounds for C, a=h'(0), b=j'(0), and bounds for the
first two scalar derivatives on a smaller closed strip. G09E_NormalizedTaylor gives
h=a*t*(1+r) and j=Delta+b*z*(1+q), where |r|+t|r'| <= A*t and
|q|+z|q'| <= B*z uniformly. Restrict t until 1+r is between 1/2 and 3/2,
h lies in (0,t₀), and t*h'/h is bounded. The function (1+r)^nu has error and weighted
derivative O(t), uniformly because nu is bounded and the base stays away from zero.
The composed error E=e(h) has |E|+t|E'|=O(t^eta) by the weighted chain rule and h=O(t).
Put H=(1+r)^nu*(1+E). Then |H-1|+t|H'|=O(t^eta), absorbing O(t) since eta<1.
Shrink t so H is positive and bounded away from zero. The corner output is
z=C*a^nu*t^nu*H, hence z=O(t^nuMin) and t*z'/z is bounded. Shrink t so 0<z<R
and it is in the output Taylor interval. Thus Q=q(z) satisfies
|Q|+t|Q'|=O(t^nuMin). Define epsilon=H*(1+Q)-1. The product rule gives
|epsilon|+t|epsilon'|=O(t^eta), since eta<nuMin and 0<t<1. Substitution gives
the asserted identity with the exact coefficient b*C*a^nu. This is precisely the
G09E_WeightedComposition conclusion; the estimates differentiate explicit functions,
not big-O notation. Choose a strictly positive final bound even if all errors vanish.
Positive-base real powers show kappa is positive continuous. Division by kappa(q)
is continuous at every diagonal parameter, where the ratio equals one. If e and e'
are jointly continuous, the quotient, product and chain formulas also prove all four
joint continuity assertions on the positive strip.

Application to inverse charts: the scalar clause quantifies over arbitrary h,j satisfying
the displayed C² hypotheses, so it applies unchanged to centered, positively oriented
smooth inverse axis or section coordinates. Differentiating the inverse identity gives
slope 1/a>0, and restricting to a compact smaller strip bounds its second derivative.
Existence of such an inverse is supplied by its chart construction, or by the geometric
clause here, and is not assumed to follow from a scalar asymptotic formula.
-/
theorem regular_section_transport :
    (∀ (m : ℕ) (F : RegularOrbitData m), Nonempty (RegularPassage F)) ∧
    (∀ (m : ℕ) (A : TransportData m), Nonempty (WeightedTransport A)) := by
  constructor
  · intro m F
    obtain ⟨V, r, R, w, ε, C, P, θ, c, s, hV, hpV, hVU, hr, hrr₀, hR, hRr₀,
      hw, hwT, hε, hC, _hγC, hreg, hsource, htarget, hPf, hPi, hPs, hPis, hPbase,
      hθs, hθbase, hθmem, hcs, hcstart, hcend, hcode, hcmem, hcref, hhit, _hderiv,
      hs, hpos, hinv, hback, hfirst⟩ := Hilbert16.localPassage
        F.parameters F.base F.domain F.field F.parameters_open F.base_mem F.domain_open
        F.field_smooth F.duration F.reference F.duration_pos F.reference_ode
        F.reference_mem F.reference_regular F.sectionRadius F.sectionRadius_pos
        F.incoming F.outgoing F.incoming_smooth F.outgoing_smooth
        F.incoming_injective F.outgoing_injective F.incoming_mem F.outgoing_mem
        F.incoming_base F.outgoing_base F.incoming_transverse F.outgoing_transverse
    -- The open time extension contains the entire closed interval required by the interface.
    have htime : Icc 0 (F.duration + w) ⊆ Ioo (-ε) (F.duration + w + ε) := by
      intro t ht
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hε) ht.1,
        lt_of_le_of_lt ht.2 (lt_add_of_pos_right _ hε)⟩
    exact ⟨{
      parameters := V
      parameters_open := hV
      parameters_sub := hVU
      base_mem := hpV
      radius := r
      radius_pos := hr
      radius_lt := hrr₀
      outputRadius := R
      outputRadius_pos := hR
      outputRadius_lt := hRr₀
      window := w
      window_pos := hw
      window_lt := hwT
      passage := P
      source_eq := hsource
      target_sub := htarget
      preserves_parameter := hPf
      inverse_preserves_parameter := hPi
      passage_smooth := hPs
      inverse_smooth := hPis
      passage_base := hPbase
      flight := θ
      flight_smooth := hθs
      flight_base := hθbase
      flight_window := hθmem
      corridor := C
      corridor_compact := hC
      corridor_regular := hreg
      path := c
      path_smooth := hcs.mono (fun _ hz ↦ ⟨hz.1, htime hz.2⟩)
      path_start := hcstart
      path_end := hcend
      path_ode := fun z hz t ht ↦ hcode z hz t (htime ht)
      path_mem := fun z hz t ht ↦ hcmem z hz t (htime ht)
      path_reference := hcref
      hit_unique := hhit
      orientation := s
      orientation_sign := hs
      oriented_derivative_pos := hpos
      inverse_derivative := hinv
      backward_path := hback
      no_earlier_hit := hfirst
    }⟩
  · intro m A
    have result := Hilbert16.weighted_composition
      A.parameters A.parameters_compact A.nu A.coeff
      A.nu_continuous A.coeff_continuous A.coeff_pos
      A.nuMin A.nuMax A.nu_min_pos A.nu_bounds
      A.t₀ A.eta A.K A.t₀_pos A.eta_pos A.eta_lt_one A.eta_lt_nu A.K_nonneg
      A.error A.error_differentiable A.error_bound A.radius A.radius_pos A.incoming A.outgoing
      A.incoming_c2.differentiable A.incoming_c2.derivative_differentiable
      A.incoming_c2.continuous A.incoming_c2.derivative_continuous
      A.incoming_c2.second_derivative_continuous
      A.outgoing_c2.differentiable A.outgoing_c2.derivative_differentiable
      A.outgoing_c2.continuous A.outgoing_c2.derivative_continuous
      A.outgoing_c2.second_derivative_continuous
      A.incoming_zero A.incoming_deriv_pos A.outgoing_deriv_pos
    rcases result with ⟨hkpos, hkc, hdc, hratio, t₁, K₁, ε,
      ht₁, hle, hlt, hK₁, hdom, hed, hexp, heb, hmap, hcont⟩
    exact ⟨{
      t₁ := t₁
      t₁_pos := ht₁
      t₁_le := hle
      t₁_lt := hlt
      K₁ := K₁
      K₁_pos := hK₁
      domain_valid := hdom
      kappa_pos := hkpos
      kappa_continuous := hkc
      delta_continuous := hdc
      coefficient_ratio := hratio
      error := ε
      error_differentiable := hed
      expansion := hexp
      error_bound := heb
      map_differentiable := hmap
      continuity := hcont
    }⟩

end Hilbert16.RegularSectionTransport
