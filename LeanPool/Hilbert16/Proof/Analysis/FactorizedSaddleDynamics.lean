/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.BoundedLipschitzForwardCurve
public import LeanPool.Hilbert16.Proof.Analysis.ScalarExponentialComparison
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.Analysis.ScalarSignedStableOrbit
public import LeanPool.Hilbert16.Proof.Analysis.ScalarBoundedExpansion
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Half-orbits and confinement in factorized saddle coordinates
Source: corrected §2.4, lines 265–267, and PROOF_ROUTE Section 2 item 4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A smooth factorized saddle chart with positive inward/outward rates has complete
axis half-orbits with exponential estimates and the local confinement characterization.
Source: G09A8_FactorizedSaddleDynamics, §2.4 lines 265–267.

Proof: fix p. Restrict the smooth coefficients to their axes. For a stable initial
value a with |a|<radius choose b with |a|<b<radius. The scalar field
F(u)=u*(-mu+f(u,0)) is smooth on (-radius,radius), hence bounded and Lipschitz on
[-b,b]. Compose it with the 1-Lipschitz clipping map to [-b,b]. Apply
boundedLipschitzForwardCurve for the resulting bounded globally Lipschitz field.
Local Lipschitz uniqueness prevents its solution from crossing zero, since zero
is an equilibrium. For positive initial data, F(u)≤-c*u≤0 until a possible first
exit, while for negative data F(u)≥-c*u≥0. The first-exit argument thus keeps the
solution between a and zero, strictly inside [-b,b], so clipping is inactive for
all nonnegative time. More explicitly, uniqueness fixes the sign, and scalar
comparison on every finite pre-exit interval gives |u(t)|≤|a|exp(-ct); continuity
contradicts any first exit at ±b. If no first exit exists the same estimate already
holds globally. At a=0 choose the constant zero solution.

The bounded forward curve initially supplies a within derivative at zero. Solve
on a short two-sided interval through a by the local smooth ODE existence theorem
used in smoothODEDependence. Uniqueness identifies it with the forward solution
on the positive overlap. Glue its negative portion to the forward curve, extending
arbitrarily beyond the short interval. This yields ordinary HasDerivAt at zero
as well as at every positive time. The positive half-line remains inside the chart.
The exponential estimate squeezes u to zero. Composition with the smooth chart,
its chain rule and exact conjugacy yield the original-field ODE and the limit e(p).
For the unstable branch apply the identical stable argument to the reversed scalar
field v'=-v*(lam+g(0,v)), then set v(t)=w(-t). This gives the estimate exp(c*t),
ordinary derivatives on the negative half-line, and the limit at negative infinity.

For confinement, pull an original-field trajectory back by H_p.symm. Every value
is in H_p(B), so both inverse identities hold. The image is open because B is open
and is contained in the partial homeomorphism source. The inverse is smooth there
by the joint smoothness hypothesis restricted to the p-slice; no derivative outside
this image is used. Differentiating H_p.symm∘H_p=id shows its derivative is the
inverse of DH_p, and conjugacy gives the factorized ODE for the pulled-back path.
If its unstable coordinate is nonzero at time zero, the same uniqueness argument
preserves its sign. Scalar comparison, or differentiating exp(-ct)*abs(v(t)) on
each finite interval, gives |v(t)|≥|v(0)|exp(ct). This contradicts |v(t)|<radius
for all nonnegative t. Thus v(0)=0. For a backward-confined path reverse time and
use the stable coordinate to obtain u(0)=0. Only bounded coordinate confinement is
used; no convergence or global completeness of the original field is assumed.

The interval margin b>|a| is essential when a is arbitrarily close to the source
boundary. The positive-tail lemma requiring smoothness on (-3a,3a) cannot directly
be applied at such a. The clipping/continuation proof above uses the given open
interval only. Zero initial coordinates and zero-dimensional parameters are allowed.
-/
theorem factorizedSaddleDynamics {m : ℕ}
    (V : Set (Fin m → ℝ)) (_hV : IsOpen V) (radius c : ℝ)
    (hradius : 0 < radius) (hc : 0 < c)
    (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (X : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (e : (Fin m → ℝ) → ℝ × ℝ) (mu lam : (Fin m → ℝ) → ℝ)
    (f g : (Fin m → ℝ) → (ℝ × ℝ) → ℝ)
    (hsource : ∀ p ∈ V,
      Ioo (-radius) radius ×ˢ Ioo (-radius) radius ⊆ (H p).source ∧ H p 0 = e p)
    (hH : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hInv : ContDiffOn ℝ ∞
      (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2)
      {q | q.1 ∈ V ∧ q.2 ∈ H q.1 '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)})
    (hf : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ f q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hg : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ g q.1 q.2)
      (V ×ˢ (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)))
    (hspeed : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      c ≤ mu p - f p z ∧ c ≤ lam p + g p z)
    (hconj : ∀ p ∈ V, ∀ z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius,
      fderiv ℝ (H p) z (z.1 * (-mu p + f p z), z.2 * (lam p + g p z)) =
        X p (H p z)) :
    let B := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
    (∀ p ∈ V, ∀ a ∈ Ioo (-radius) radius, ∃ u : ℝ → ℝ, u 0 = a ∧
        (∀ t ∈ Ici 0, u t ∈ Ioo (-radius) radius ∧
          HasDerivAt u (u t * (-mu p + f p (u t, 0))) t ∧
          HasDerivAt (fun s ↦ H p (u s, 0)) (X p (H p (u t, 0))) t ∧
          |u t| ≤ |a| * Real.exp (-c * t)) ∧
        Tendsto (fun t ↦ H p (u t, 0)) atTop (𝓝 (e p))) ∧
      (∀ p ∈ V, ∀ a ∈ Ioo (-radius) radius, ∃ v : ℝ → ℝ, v 0 = a ∧
        (∀ t ∈ Iic 0, v t ∈ Ioo (-radius) radius ∧
          HasDerivAt v (v t * (lam p + g p (0, v t))) t ∧
          HasDerivAt (fun s ↦ H p (0, v s)) (X p (H p (0, v t))) t ∧
          |v t| ≤ |a| * Real.exp (c * t)) ∧
        Tendsto (fun t ↦ H p (0, v t)) atBot (𝓝 (e p))) ∧
      (∀ p ∈ V, ∀ path : ℝ → ℝ × ℝ,
        (∀ t ∈ Ici 0, path t ∈ H p '' B ∧ HasDerivAt path (X p (path t)) t) →
          ((H p).symm (path 0)).2 = 0) ∧
      (∀ p ∈ V, ∀ path : ℝ → ℝ × ℝ,
        (∀ t ∈ Iic 0, path t ∈ H p '' B ∧ HasDerivAt path (X p (path t)) t) →
          ((H p).symm (path 0)).1 = 0) := by
  intro B
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hzero : (0 : ℝ) ∈ Ioo (-radius) radius := ⟨neg_neg_of_pos hradius, hradius⟩
  have hHs (p) (hp : p ∈ V) : ContDiffOn ℝ ∞ (H p) B :=
    hH.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hp, hz⟩)
  have hfs (p) (hp : p ∈ V) : ContDiffOn ℝ ∞ (f p) B :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hp, hz⟩)
  have hgs (p) (hp : p ∈ V) : ContDiffOn ℝ ∞ (g p) B :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hp, hz⟩)
  have hHd (p) (hp : p ∈ V) (z) (hz : z ∈ B) :
      HasFDerivAt (H p) (fderiv ℝ (H p) z) z :=
    ((hHs p hp).contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hcoordinate (p) (hp : p ∈ V) (path : ℝ → ℝ × ℝ) (t : ℝ)
      (hpt : path t ∈ H p '' B) (hdt : HasDerivAt path (X p (path t)) t) :
      (H p).symm (path t) ∈ B ∧
      HasDerivAt (fun s ↦ (H p).symm (path s))
        (((H p).symm (path t)).1 * (-mu p + f p ((H p).symm (path t))),
          ((H p).symm (path t)).2 * (lam p + g p ((H p).symm (path t)))) t := by
    obtain ⟨z, hz, heq⟩ := hpt
    have hinv : (H p).symm (path t) = z := by
      rw [← heq]
      exact (H p).left_inv ((hsource p hp).1 hz)
    have hI : ContDiffOn ℝ ∞ (H p).symm (H p '' B) :=
      hInv.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨hp, hy⟩)
    have hIo : IsOpen (H p '' B) :=
      (H p).isOpen_image_of_subset_source hB (hsource p hp).1
    have hId := ((hI.contDiffAt (hIo.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt
      (by simp)).hasFDerivAt
    have hevent : (fun y ↦ (H p).symm (H p y)) =ᶠ[𝓝 z] id := by
      filter_upwards [hB.mem_nhds hz] with y hy
      exact (H p).left_inv ((hsource p hp).1 hy)
    have hid := (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq hevent
    have hlinear := (hId.comp z (hHd p hp z hz)).unique hid
    have heval := congrArg
      (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦
        L (z.1 * (-mu p + f p z), z.2 * (lam p + g p z))) hlinear
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      hconj p hp z hz] at heval
    refine ⟨by rw [hinv]; exact hz, ?_⟩
    have hId' := hId
    rw [heq] at hId'
    convert hId'.comp_hasDerivAt t hdt using 1
    · rfl
    · rw [hinv, ← heq]
      exact heval.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp a ha
    have hA : ContDiffOn ℝ 1 (fun u ↦ mu p - f p (u, 0)) (Ioo (-radius) radius) :=
      contDiffOn_const.sub (((hfs p hp).of_le (by simp)).comp
        (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ ⟨hu, hzero⟩))
    obtain ⟨u, hu0, hu, hlim⟩ := scalarSignedStableOrbit
      (fun u ↦ mu p - f p (u, 0)) radius c a hradius hc ha hA
      (fun u hu ↦ (hspeed p hp (u, 0) ⟨hu, hzero⟩).1)
    refine ⟨u, hu0, ?_, ?_⟩
    · intro t ht
      obtain ⟨hut, hdu, hbu⟩ := hu t ht
      have hdu' : HasDerivAt u (u t * (-mu p + f p (u t, 0))) t := by
        convert hdu using 1
        ring
      refine ⟨hut, hdu', ?_, hbu⟩
      convert (hHd p hp (u t, 0) ⟨hut, hzero⟩).comp_hasDerivAt t
        (hdu'.prodMk (hasDerivAt_const t (0 : ℝ))) using 1
      · rfl
      · simpa using (hconj p hp (u t, 0) ⟨hut, hzero⟩).symm
    · have hcont := (hHd p hp (0, 0) ⟨hzero, hzero⟩).continuousAt
      have hh := hcont.tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds)
      have hcenter : H p (0, 0) = e p := (hsource p hp).2
      simpa only [hcenter, Function.comp_def] using hh
  · intro p hp a ha
    have hA : ContDiffOn ℝ 1 (fun v ↦ lam p + g p (0, v)) (Ioo (-radius) radius) :=
      contDiffOn_const.add (((hgs p hp).of_le (by simp)).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun v hv ↦ ⟨hzero, hv⟩))
    obtain ⟨w, hw0, hw, hlim⟩ := scalarSignedStableOrbit
      (fun v ↦ lam p + g p (0, v)) radius c a hradius hc ha hA
      (fun v hv ↦ (hspeed p hp (0, v) ⟨hzero, hv⟩).2)
    refine ⟨fun t ↦ w (-t), by simpa using hw0, ?_, ?_⟩
    · intro t ht
      obtain ⟨hwt, hdw, hbw⟩ := hw (-t) (neg_nonneg.mpr ht)
      have hdv : HasDerivAt (fun s ↦ w (-s))
          (w (-t) * (lam p + g p (0, w (-t)))) t := by
        convert hdw.comp t (hasDerivAt_id t).neg using 1 <;> first | rfl | ring
      refine ⟨hwt, hdv, ?_, by simpa using hbw⟩
      convert (hHd p hp (0, w (-t)) ⟨hzero, hwt⟩).comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk hdv) using 1
      · rfl
      · simpa using (hconj p hp (0, w (-t)) ⟨hzero, hwt⟩).symm
    · have hcont := (hHd p hp (0, 0) ⟨hzero, hzero⟩).continuousAt
      have hh := hcont.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (hlim.comp tendsto_neg_atBot_atTop))
      have hcenter : H p (0, 0) = e p := (hsource p hp).2
      simpa only [hcenter, Function.comp_def] using hh
  · intro p hp path hpath
    let z : ℝ → ℝ × ℝ := fun t ↦ (H p).symm (path t)
    have hz (t : ℝ) (ht : 0 ≤ t) :=
      hcoordinate p hp path t (hpath t ht).1 (hpath t ht).2
    apply scalarBoundedExpansion (fun t ↦ (z t).2)
      (fun t ↦ (z t).2 * (lam p + g p (z t))) radius c hc
    · intro t ht
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t ht).2
    · intro t ht
      exact (abs_le.mpr ⟨(hz t ht).1.2.1.le, (hz t ht).1.2.2.le⟩)
    · intro t ht
      have hh := mul_le_mul_of_nonneg_right (hspeed p hp (z t) (hz t ht).1).2
        (sq_nonneg (z t).2)
      nlinarith
  · intro p hp path hpath
    let z : ℝ → ℝ × ℝ := fun t ↦ (H p).symm (path t)
    have hz (t : ℝ) (ht : t ≤ 0) :=
      hcoordinate p hp path t (hpath t ht).1 (hpath t ht).2
    have hresult := scalarBoundedExpansion (fun t ↦ (z (-t)).1)
      (fun t ↦ -(z (-t)).1 * (-mu p + f p (z (-t)))) radius c hc
      (fun t ht ↦ by
        have hh := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t)
          (hz (-t) (neg_nonpos.mpr ht)).2
        convert hh.comp t (hasDerivAt_id t).neg using 1 <;> first | rfl | (dsimp [z]; ring))
      (fun t ht ↦ abs_le.mpr ⟨(hz (-t) (neg_nonpos.mpr ht)).1.1.1.le,
        (hz (-t) (neg_nonpos.mpr ht)).1.1.2.le⟩)
      (fun t ht ↦ by
        have hh := mul_le_mul_of_nonneg_right
          (hspeed p hp (z (-t)) (hz (-t) (neg_nonpos.mpr ht)).1).1
          (sq_nonneg (z (-t)).1)
        nlinarith)
    simpa [z] using hresult

end Hilbert16
