/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.AxisNormalization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.Hilbert16.Paper.RecoveredDulacOrbit

/-!
# Weighted orbit graphs after axis normalization

Source: manuscript §2.4, draft Lemma 2.3 (published as Lemma 7.1), corrected by PROOF_ROUTE.md
§2 item 4.
This is the remaining rescaling, logarithmic passage and scalar transport step.
The rate bounds, normalized charts and fixed physical sections are supplied by
factorized_saddle_preparation. Physical-time reconstruction is proved separately.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Normalized coordinates give a weighted Dulac expansion and an actual orbit graph.

Source: manuscript §2.4, lines 265–274; PROOF_ROUTE.md §2 items 4–5.
Proof: Put A=(mu-f)/(lam+g), U0(p)=N.uChart.forward(p,r) and
V0(p)=N.vChart.forward(p,r). The supplied section bounds give positive U0,V0<delta.
Their smooth dependence and compactness bound both above and away from zero on P.
Rescale the mixed error to E(p,x,y)=normalizedError(p,U0*x,V0*y). Its open domain
is the inverse image of the signed normalized rectangle under this smooth rescaling;
it contains P times the closed unit square. The derivative chain rule rescales the
mixed bound by U0*V0, bounded by delta squared. The decay bound is unchanged.
Apply G09C_LogPassageEstimate with the supplied nuMin,nuMax,decay,eta and
M=N.bound*delta^2. Its joint continuity premise follows from smooth mu/lam.

For 0<t<r let s=N.vChart.forward(p,t)/V0 and, for t≤v≤r, set
U(v)=N.uChart.inverse(p,U0*X(p,s,N.vChart.forward(p,v)/V0)). Strict increase of
the v chart gives 0<s<1. The positive normalized orbit satisfies 0<X≤1.
Thus its inverse u argument is in (0,U0], giving 0<U≤r. The smooth domain in
G09C contains the closed triangular passage, so this formula extends smoothly
near both v endpoints. The two inverse identities give U(t)=r and U(r)=D(p,t).
Differentiate those identities and the axis logarithmic identities. Substitution
of the explicit normalized error gives U'=U*(-mu+f)/(v*(lam+g)) on the entire
closed interval. The speed bounds make this derivative negative, so U(r)<r.
This also supplies the continuous graph and its ordinary endpoint derivatives.

The normalized exit is d(p,s)=s^(mu/lam)*(1+e(p,s)). Multiply by U0 and use
G09E_RegularSectionTransport for incoming N.vChart.forward/V0 and outgoing
N.uChart.inverse. To obtain one common scalar strip, restrict the open parameter
neighborhood so V0 remains bounded away from zero near P, and shrink the scalar
radius until the incoming strip lies in (0,1) and outgoing arguments lie in the
inverse-chart domain. Smoothness implies ScalarC2On via G09F_ScalarSmoothStrip.
The incoming slope is 1/V0 and outgoing slope is 1. Hence the coefficient is
U0*V0^(-mu/lam), positive and continuous. The transport theorem provides the
weighted error and all four joint continuities. Choose its input radius further
below r. Continuity of the positive coefficient gives the ratio limit at every
diagonal parameter point by division of continuous functions. If P is empty,
all parameter assertions are vacuous and arbitrary positive constants suffice.
No parameter derivative at t=0, nonresonance condition, or arbitrary trajectory
extension outside the finite passage is assumed. -/
theorem normalized_dulac_orbit_graph {m : ℕ}
    (V P : Set (Fin m → ℝ)) (_hV : IsOpen V) (hP : IsCompact P) (hPV : P ⊆ V)
    (radius c : ℝ) (_hradius : 0 < radius) (_hc : 0 < c)
    (mu lam : (Fin m → ℝ) → ℝ)
    (hmu : ContDiffOn ℝ ∞ mu V) (hlam : ContDiffOn ℝ ∞ lam V)
    (hrates : ∀ p ∈ V, 0 < mu p ∧ 0 < lam p)
    (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (_hf : ContDiffOn ℝ ∞ (fun q ↦ f q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (_hg : ContDiffOn ℝ ∞ (fun q ↦ g q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hzero : ∀ p ∈ V, f p 0 = 0 ∧ g p 0 = 0)
    (_hspeed : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      c ≤ mu p - f p z ∧ c ≤ lam p + g p z)
    (nuMin nuMax : ℝ) (hmin : 0 < nuMin)
    (hnu : ∀ p ∈ P, nuMin ≤ mu p / lam p ∧ mu p / lam p ≤ nuMax)
    (N : AxisNormalization.Data (fun p z ↦ (mu p - f p z) / (lam p + g p z)) P
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)) nuMin)
    (decay eta delta r : ℝ)
    (hdecay : 0 < decay) (hdecay_min : decay < nuMin)
    (heta : 0 < eta) (heta_one : eta < 1) (heta_decay : eta < decay)
    (hdelta : 0 < delta) (hdeltab : delta ≤ N.boundRadius)
    (hdec : ∀ p ∈ P, ∀ z ∈ Icc 0 delta ×ˢ Icc 0 delta,
      decay ≤ mu p / lam p - AxisNormalization.normalizedError
        (fun p z ↦ (mu p - f p z) / (lam p + g p z))
        N.uChart.inverse N.vChart.inverse p z)
    (hr : 0 < r) (_hrr : r < radius) (hrin : r < N.inputRadius)
    (hsections : ∀ p ∈ P, N.uChart.forward p r ∈ Ioo 0 delta ∧
      N.vChart.forward p r ∈ Ioo 0 delta) :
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
    ∃ (t₀ K : ℝ) (C : (Fin m → ℝ) → ℝ) (D : (Fin m → ℝ) → ℝ → ℝ),
      t₀ < r ∧ expansion (fun _ ↦ 0) C D t₀ eta K ∧
      (∀ p ∈ P, ∀ t ∈ Ioo 0 t₀, ∃ U : ℝ → ℝ,
        ContinuousOn U (Icc t r) ∧ U t = r ∧ U r = D p t ∧ D p t < r ∧
        (∀ v ∈ Icc t r, 0 < U v ∧ U v ≤ r) ∧
        (∀ v ∈ Icc t r, HasDerivAt U
          (U v * (-mu p + f p (U v, v)) / (v * (lam p + g p (U v, v)))) v)) := by
  -- The supplied normalization data already contain local smoothness and positivity.
  clear _hV _hradius _hc _hf _hg _hspeed _hrr
  dsimp only
  let A := fun p z ↦ (mu p - f p z) / (lam p + g p z)
  have hA0 (p) (hp : p ∈ P) : A p (0, 0) = mu p / lam p := by
    have hz := hzero p (hPV hp)
    change f p (0, 0) = 0 ∧ g p (0, 0) = 0 at hz
    simp only [A, hz.1, hz.2, sub_zero, add_zero]
  have hnuA : ∀ p ∈ P, nuMin ≤ A p (0, 0) ∧ A p (0, 0) ≤ nuMax := by
    intro p hp
    rw [hA0 p hp]
    exact hnu p hp
  have hcont : ContinuousOn (fun p ↦ A p (0, 0)) P :=
    ((hmu.continuousOn.mono hPV).div (hlam.continuousOn.mono hPV)
      (fun p hp ↦ (hrates p (hPV hp)).2.ne')).congr (fun p hp ↦ hA0 p hp)
  have hdecA : ∀ p ∈ P, ∀ z ∈ Icc 0 delta ×ˢ Icc 0 delta,
      decay ≤ A p (0, 0) - AxisNormalization.normalizedError A
        N.uChart.inverse N.vChart.inverse p z := by
    intro p hp z hz
    rw [hA0 p hp]
    exact hdec p hp z hz
  obtain ⟨Q⟩ := rescaled_dulac_passage A P hP _ nuMin nuMax N hmin hnuA hcont
    decay eta delta r hdecay heta heta_one heta_decay hdelta hdeltab hdecA hr hrin hsections
  obtain ⟨t₀, K, C, htr, ht₀, _, hK, hzc, hCc, hCp, hDd, hDc, hDdc,
    ⟨e, hed, hec, hedc, hexp, heb⟩, hratio⟩ :=
    rescaled_dulac_transport A P hP _ nuMin nuMax N hmin hnuA hcont r eta hr hrin
      heta heta_one (heta_decay.trans hdecay_min)
      (fun p hp ↦ ⟨(hsections p hp).1.1, (hsections p hp).2.1⟩) Q
  refine ⟨t₀, K, C, Q.physicalExit, htr,
    ⟨ht₀, heta, hK, hzc, hCc, hCp, hDd, hDc, hDdc,
      ⟨e, hed, hec, hedc, ?_, heb⟩, hratio⟩, ?_⟩
  · intro p hp t ht
    simpa only [hA0 p hp] using hexp p hp t ht
  · intro p hp t ht
    have hsections' : ∀ p ∈ P,
        N.uChart.forward p r ∈ Ioo 0 N.outputRadius ∧
        N.vChart.forward p r ∈ Ioo 0 N.outputRadius := fun p hp ↦
      ⟨⟨(hsections p hp).1.1,
          (hsections p hp).1.2.trans_le hdeltab |>.trans N.boundRadius_lt⟩,
        ⟨(hsections p hp).2.1,
          (hsections p hp).2.2.trans_le hdeltab |>.trans N.boundRadius_lt⟩⟩
    obtain ⟨U, hUc, hUt, hUr, hDr, hUb, hUd⟩ :=
      recovered_dulac_orbit A P _ nuMin N r eta hr hrin hsections' Q p hp t
        ⟨ht.1, ht.2.trans htr⟩
    refine ⟨U, hUc, hUt, hUr, hDr, hUb, ?_⟩
    intro v hv
    convert hUd v hv using 1
    dsimp only [A]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end Hilbert16
