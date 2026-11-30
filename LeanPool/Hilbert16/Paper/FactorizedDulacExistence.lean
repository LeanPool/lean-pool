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
public import LeanPool.Hilbert16.Paper.FactorizedSaddlePreparation
public import LeanPool.Hilbert16.Paper.NormalizedDulacOrbitGraph
public import LeanPool.Hilbert16.Paper.PositiveCompactClock

/-!
# Weighted Dulac expansion in factorized coordinates

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), lines 265–274, corrected by
`coord/PROOF_ROUTE.md`, Section 2 items 4–5. DAG: G09F_FactorizedDulacExistence.
This constructs the coordinate solution; chart conjugacy and first-exit uniqueness
are proved separately in the parent, with no additional hypothesis on the input field.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A factorized smooth saddle has genuine forward passages with a uniform weighted
power expansion, on a compact parameter set.

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), lines 265–274; corrected
forward direction and
axis normalization in PROOF_ROUTE Section 2 items 4–5.

Proof: If P is empty take u0=v0=radius/2, t0=radius/4, nu_min=1, eta=1/2,
K=1 and arbitrary C,D,e; all parameter-indexed clauses are vacuous. Otherwise
compactness and positive rates give positive lower and finite upper bounds on
nu=mu/lam. The coefficient A=(mu-f)/(lam+g) is smooth and positive on the open
rectangle by the speed bound, with A(p,0)=nu(p). Apply G09B_AxisNormalization.
It supplies smooth oriented axis maps Phi,Psi and their inverses, all tangent to
the identity, and the mixed error bound |E|+|U E_U| <= M U V. Choose
0<eta<min(1,c0) with 0<c0<nu_min. Its positive_decay clause shrinks the output
square so nu-E>=c0 uniformly. Choose constant physical sections u0,v0 in the
common input rectangle whose images U0(p),V0(p) lie strictly inside this square.
Compactness and positivity bound U0,V0 above and away from zero.

Rescale x=U/U0,y=V/V0,s=Psi(t)/V0. The rescaled error is smooth on an open
neighborhood of P times the unit square. The mixed bound rescales by the bounded
factor U0*V0, and the lower decay rate is unchanged. Apply G09C_LogPassageEstimate
to obtain the actual positive solution x(p,s,y), x(p,s,s)=1, and its exit
 d(p,s)=s^nu*(1+e(p,s)), with |e|+s|e_s|<=K*s^eta. The original smooth rates
supply the parameter continuity premise. Take
 D(p,t)=Phi_inverse(p,U0(p)*d(p,Psi(p,t)/V0(p))).
Apply G09E's weighted scalar transport to the corner U0*d, the incoming map
Psi/V0 and outgoing map Phi_inverse. Their smooth strip hypotheses follow from
the smooth axis charts and their positive slopes; Taylor bounds and compactness
supply common domains. The coefficient is C=U0*V0^(-nu), since the two axis
maps are tangent to identity. Shrink t0 below v0 and all composition domains.
Transport gives the stated weighted expansion and all four joint continuities.
C is positive and continuous, so C(p)/C(q) tends to 1 at each diagonal point.

For each positive t<t0, invert the axis maps along the positive normalized orbit
on v in [t,v0]. Differentiating the inverse identities and the logarithmic
normalization identities gives du/dv=-u*(mu-f)/(v*(lam+g)). The inverse u chart
is increasing, so u remains positive and at most u0. The reciprocal vertical
speed 1/(v*(lam+g(p,u(v),v))) is smooth and positive on this compact segment.
Integrate it from t to v to obtain a strictly increasing finite clock. Extend the
orbit slightly past its two endpoints using G09D local smooth ODE existence,
then invert the clock on an open interval about its closed image. The resulting
path solves (u*(-mu+f),v*(lam+g)) with ordinary derivatives even at the endpoints.
The speed lower bound makes u strictly decrease and v strictly increase. Thus
the flight time is positive, 0<D<u0, and the stated pre-exit bounds hold.
No arbitrary extension of a path outside this interval is identified here.

Edge cases: P may be empty or have no interior; m may be zero; nu may equal one
or be below one. No derivative at t=0 is asserted. For the linear saddle
(-2u,v), the forward map is u0*(t/v0)^2, verifying the corrected exponent.
-/
theorem factorized_dulac_existence {m : ℕ}
    (V P : Set (Fin m → ℝ)) (hV : IsOpen V) (hP : IsCompact P) (hPV : P ⊆ V)
    (radius c : ℝ) (hradius : 0 < radius) (hc : 0 < c)
    (mu lam : (Fin m → ℝ) → ℝ)
    (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, 0 < mu p ∧ 0 < lam p)
    (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun q ↦ f q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hg : ContDiffOn ℝ ∞ (fun q ↦ g q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hzero : ∀ p ∈ V, f p 0 = 0 ∧ g p 0 = 0)
    (hspeed : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      c ≤ mu p - f p z ∧ c ≤ lam p + g p z) :
    let expansion := fun (delta C : (Fin m → ℝ) → ℝ)
      (R : (Fin m → ℝ) → ℝ → ℝ) (a η K : ℝ) ↦
      0 < a ∧ 0 < η ∧ 0 < K ∧ ContinuousOn delta P ∧ ContinuousOn C P ∧
      (∀ p ∈ P, 0 < C p) ∧
      (∀ p ∈ P, DifferentiableOn ℝ (R p) (Ioo 0 a)) ∧
      ContinuousOn (fun z ↦ R z.1 z.2) (P ×ˢ Ioo 0 a) ∧
      ContinuousOn (fun z ↦ deriv (R z.1) z.2) (P ×ˢ Ioo 0 a) ∧
      (∃ e : (Fin m → ℝ) → ℝ → ℝ,
        (∀ p ∈ P, DifferentiableOn ℝ (e p) (Ioo 0 a)) ∧
        ContinuousOn (fun z ↦ e z.1 z.2) (P ×ˢ Ioo 0 a) ∧
        ContinuousOn (fun z ↦ deriv (e z.1) z.2) (P ×ˢ Ioo 0 a) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 a,
          R p t = delta p + C p * t ^ (mu p / lam p) * (1 + e p t)) ∧
        (∀ p ∈ P, ∀ t ∈ Ioo 0 a, |e p t| + t * |deriv (e p) t| ≤ K * t ^ η)) ∧
      (∀ p₀ ∈ P,
        Tendsto (fun z : (Fin m → ℝ) × (Fin m → ℝ) ↦ C z.1 / C z.2)
          (𝓝[P ×ˢ P] (p₀, p₀)) (𝓝 1))
    let isPassage := fun (p : Fin m → ℝ) (u₀ v₀ t d T : ℝ)
      (path : ℝ → ℝ × ℝ) ↦
      0 < T ∧ path 0 = (u₀, t) ∧ path T = (d, v₀) ∧ 0 < d ∧ d < u₀ ∧
      (∀ s ∈ Ico 0 T, 0 < (path s).1 ∧ (path s).1 ≤ u₀ ∧
        0 < (path s).2 ∧ (path s).2 < v₀) ∧
      (∀ s ∈ Icc 0 T, HasDerivAt path
        ((path s).1 * (-mu p + f p (path s)),
          (path s).2 * (lam p + g p (path s))) s)
    ∃ (u₀ v₀ t₀ nu_min eta K : ℝ) (C : (Fin m → ℝ) → ℝ)
      (D : (Fin m → ℝ) → ℝ → ℝ),
      0 < u₀ ∧ 0 < v₀ ∧ u₀ < radius ∧ v₀ < radius ∧ t₀ < v₀ ∧
      0 < nu_min ∧ (∀ p ∈ P, nu_min ≤ mu p / lam p) ∧
      eta < 1 ∧ eta < nu_min ∧ expansion (fun _ ↦ 0) C D t₀ eta K ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, ∃ T path,
        isPassage p u₀ v₀ t (D p t) T path) := by
  dsimp only
  obtain ⟨nuMin, nuMax, hmin, hnu, N, decay, eta, delta, r,
    hdecay, hdecay_min, heta, heta_one, heta_decay, hdelta, hdeltab,
    hdec, hr, hrr, hrin, hsections⟩ :=
    factorized_saddle_preparation V P hV hP hPV radius c hradius hc mu lam hmu hlam
      hrates f g hf hg hzero hspeed
  obtain ⟨t₀, K, C, D, ht₀r, hexp, hgraph⟩ :=
    normalized_dulac_orbit_graph V P hV hP hPV radius c hradius hc mu lam hmu hlam
      hrates f g hf hg hzero hspeed nuMin nuMax hmin hnu N decay eta delta r
      hdecay hdecay_min heta heta_one heta_decay hdelta hdeltab hdec hr hrr hrin hsections
  refine ⟨r, r, t₀, nuMin, eta, K, C, D, hr, hr, hrr, hrr, ht₀r,
    hmin, fun p hp ↦ (hnu p hp).1, heta_one, heta_decay.trans hdecay_min, hexp, ?_⟩
  intro p hp t ht
  obtain ⟨U, hUc, hUt, hUr, hDr, hUb, hUd⟩ := hgraph p hp t ht
  have htr : t < r := ht.2.trans ht₀r
  have hgp : ContinuousOn (g p) (Ioo (-radius) radius ×ˢ Ioo (-radius) radius) :=
    (hg.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz ↦ ⟨hPV hp, hz⟩)).continuousOn
  have hmem (v) (hv : v ∈ Icc t r) :
      (U v, v) ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius :=
    ⟨⟨(neg_neg_of_pos hradius).trans (hUb v hv).1, (hUb v hv).2.trans_lt hrr⟩,
      ⟨(neg_neg_of_pos hradius).trans (ht.1.trans_le hv.1), hv.2.trans_lt hrr⟩⟩
  let w : ℝ → ℝ := fun v ↦ v * (lam p + g p (U v, v))
  have hw : ContinuousOn w (Icc t r) :=
    continuousOn_id.mul (continuousOn_const.add
      (hgp.comp (hUc.prodMk continuousOn_id) hmem))
  have hwpos (v) (hv : v ∈ Icc t r) : 0 < w v :=
    mul_pos (ht.1.trans_le hv.1)
      (hc.trans_le (hspeed p (hPV hp) (U v, v) (hmem v hv)).2)
  obtain ⟨T, theta, hT, htheta0, hthetaT, _, htheta_mem, htheta_lt, htheta_der⟩ :=
    positive_compact_clock t r htr w hw hwpos
  let path : ℝ → ℝ × ℝ := fun s ↦ (U (theta s), theta s)
  refine ⟨T, path, hT, ?_, ?_, ?_, hDr, ?_, ?_⟩
  · simp only [path, htheta0, hUt]
  · simp only [path, hthetaT, hUr]
  · rw [← hUr]
    exact (hUb r ⟨htr.le, le_rfl⟩).1
  · intro s hs
    have hv := htheta_mem s ⟨hs.1, hs.2.le⟩
    exact ⟨(hUb _ hv).1, (hUb _ hv).2, ht.1.trans_le hv.1, htheta_lt s hs⟩
  · intro s hs
    have hv := htheta_mem s hs
    have hu : HasDerivAt (fun s ↦ U (theta s))
        (U (theta s) * (-mu p + f p (U (theta s), theta s))) s := by
      have hcomp := (hUd (theta s) hv).comp s (htheta_der s hs)
      change HasDerivAt (fun s ↦ U (theta s))
        ((U (theta s) * (-mu p + f p (U (theta s), theta s)) / w (theta s)) *
          w (theta s)) s at hcomp
      simpa only [div_mul_cancel₀ _ (hwpos _ hv).ne'] using hcomp
    exact hu.prodMk (htheta_der s hs)

end Hilbert16
