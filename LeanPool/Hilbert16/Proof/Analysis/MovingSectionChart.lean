/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Tactic.LinearCombination

/-!
# Smooth coordinates for a moving planar section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09E_MovingSectionChart`.

This is the parameter-preserving local coordinate construction needed to turn a moving
section parametrization into a scalar defining function. It expands a step omitted in
the source. The data are raw functions and Mathlib's `OpenPartialHomeomorph`; the scalar
coordinates are actual components of its inverse. No field or flow is assumed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

private theorem augmentedDerivativeEquiv
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (D : Q × (ℝ × ℝ) →L[ℝ] Q × (ℝ × ℝ)) (L : Q × ℝ →L[ℝ] ℝ × ℝ) (n : ℝ × ℝ)
    (hform : ∀ v : Q × (ℝ × ℝ), D v = (v.1, L (v.1, v.2.1) + v.2.2 • n))
    (hd : (L (0, 1)).1 * n.2 - (L (0, 1)).2 * n.1 ≠ 0) :
    ∃ A : (Q × (ℝ × ℝ)) ≃L[ℝ] (Q × (ℝ × ℝ)), (A : _ →L[ℝ] _) = D := by
  let a : ℝ × ℝ := L (0, 1)
  let Δ : ℝ := a.1 * n.2 - a.2 * n.1
  change Δ ≠ 0 at hd
  have hDa (t : ℝ) : L (0, t) = t • a := by
    change L (0, t) = t • L (0, 1)
    rw [← map_smul]
    congr 1
    simp
  have hinj : Function.Injective D := by
    apply D.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D v = 0 at hv
    rw [hform v] at hv
    have hp : v.1 = 0 := congrArg Prod.fst hv
    have hz : L (v.1, v.2.1) + v.2.2 • n = 0 :=
      congrArg Prod.snd hv
    rw [hp, hDa] at hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hy : v.2.1 * Δ = 0 := by
      dsimp [Δ]
      linear_combination n.2 * h1 - n.1 * h2
    have hr : v.2.2 * Δ = 0 := by
      dsimp [Δ]
      linear_combination a.1 * h2 - a.2 * h1
    exact Prod.ext hp (Prod.ext ((mul_eq_zero.mp hy).resolve_right hd)
      ((mul_eq_zero.mp hr).resolve_right hd))
  exact ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv,
    by ext v <;> rfl⟩

/-- A smooth moving section, together with a fixed transverse vector, gives jointly
smooth section and transverse coordinates on a local open image.

Source: §2.4, lines 269–274 of `Hilbert16_PowerLowerBound_Proof.tex`, supplemented by
`coord/PROOF_ROUTE.md`, Section 2, item 4, and the eight proof steps of
`dag/nodes/G09E_MovingSectionChart.json`.

The arbitrary open neighborhoods `U` and `W` prescribe how far to restrict the source
and target. Taking them to be the whole spaces gives the unrestricted local assertion.
The source is exactly one product with a common positive radius. The target `N` is the
actual open image, and need not be a product. The coordinates `κ` and `ψ` are defined
by projections of the inverse, including outside `N`, but conclusions concern only the
displayed chart domains. Spatial derivatives hold the parameter fixed.

Proof:

1. Write s(p,y)=σ(p,y), a(p,y)=Ds(p,y)[(0,1)], and B(p,y)[dp]=Ds(p,y)[(dp,0)].
The slice chain rule identifies a(p,y) with deriv (σ p) y. On the open lifted domain
Sstar={(p,(y,r)) | (p,y)∈S}, H(p,(y,r))=(p,σ(p,y)+r*n) is smooth, and
DH(p,y,r)[dp,dy,dr]=(dp,B(p,y)[dp]+dy*a(p,y)+dr*n).
By M_G01Q_ContinuousFDerivOn the derivative Ds is continuous on S. Thus a and the
determinant Δ(p,y)=a(p,y).1*n.2-a(p,y).2*n.1 are continuous on S. The composition
derivatives use M_G09D_FrechetChainRule; the remaining projection and algebra rules
are elementary.

2. Whenever Δ≠0, invert DH explicitly. For output (dp,dz), put w=dz-B(p,y)[dp],
dy=(n.2*w.1-n.1*w.2)/Δ, and dr=(a(p,y).1*w.2-a(p,y).2*w.1)/Δ. Expanding the two
coordinates shows dy*a+dr*n=w; substitution in the reverse direction recovers dy,dr.
This gives a linear equivalence. M_G11A_LinearEquivContinuous makes it continuous.
The domain is complete because it is finite-dimensional over the complete field ℝ.
This construction applies at every point with nonzero determinant.

3. At b=(p₀,(0,0)) the hypothesis gives Δ≠0. Smoothness on Sstar gives C1 at b.
M_G11_C1InverseChartSource constructs e₀ with b in its source and total forward map H.
Both domains are open, both inverse identities hold there, and H(b) is in the target.

4. The set Sgood={(p,y)∈S | Δ(p,y)≠0} is open and contains (p₀,0). Intersect e₀.source,
the lifted inverse image of Sgood, U, and e₀⁻¹(W). This set A is open and contains b;
the last condition is relatively open in e₀.source by continuity of e₀ there. Choose
ε>0 with ball(b,ε)⊆A. Put ρ=ε/2 and V=ball(p₀,ε/2). The product norm is the maximum
of its component norms, so R=V×((-ρ,ρ)×(-ρ,ρ)) lies in A. Use M_C09_OpenChartRestriction
to restrict e₀ to R. The new chart e has source exactly R and unchanged forward and
inverse functions. Its target N=e₀.target∩e₀.symm⁻¹(R)=H(R) is open and lies in W.
The source lies in U and its projection lies in Sgood. In particular ρ>0 and p₀∈V.

5. The forward map is smooth throughout R. For each w∈N, e.symm(w) lies in R, where
step 2 supplies an invertible derivative. M_G11A_SmoothInverseChart applied at this w
gives smoothness of e.symm at w. Applying it at every w yields smoothness on all of N;
no common smooth neighborhood is inferred from a single assertion at the basepoint.
Writing e.symm(p,z)=(p',(y,r)), the right-inverse identity and the first component of
H give p'=p. Projection gives jointly smooth κ and ψ and the inverse decomposition.

6. Apply the left-inverse identity at (p,(y,r))∈R. It gives membership of
(p,σ(p,y)+r*n) in N and the coordinate equations κ=y and ψ=r. Conversely, for (p,z)∈N,
inverse-source membership gives p∈V and |κ(p,z)|,|ψ(p,z)|<ρ, while the right-inverse
identity gives z=σ(p,κ(p,z))+ψ(p,z)*n. Thus ψ=0 implies the section equation.
If z=σ(p,κ(p,z)), then (p,(κ(p,z),0))∈R, so the left-inverse identity gives ψ(p,z)=0.
These are elementary consequences of the chart identities on their correct domains.

7. For (p,z)∈N put y=κ(p,z) and r=ψ(p,z). For all sufficiently small h we have
(p,(y,r+h))∈R and ψ(p,z+h*n)=r+h. Differentiate at zero by
M_G09D_FrechetChainRule to get D_z ψ(p,z)[n]=1. At a section point, for sufficiently
small h, (p,(y+h,0))∈R and ψ(p,σ(p,y+h))=0. Differentiation at zero gives
D_z ψ(p,σ(p,y))[deriv (σ p) y]=0. Openness of N and joint smoothness justify the
spatial slice derivatives; the parameter is fixed in both chain-rule applications.

8. Collect these assertions. Taking r=0 in the source restriction proves determinant
nonvanishing on V×(-ρ,ρ). The choice of arbitrary U,W proves the neighborhood clause.

Edge cases: Q may have dimension zero. The determinant may have either sign, and no
global injectivity of σ is required. For Q=ℝ, σ(p,y)=(y,p+y²) and n=(0,1), the
coordinates are κ(p,z)=z.1 and ψ(p,z)=z.2-p-z.1². They satisfy both derivative
identities, and the nonzero parameter derivative of ψ is retained in the joint map.
-/
theorem movingSectionChart
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (p₀ : Q) (S : Set (Q × ℝ)) (σ : Q → ℝ → ℝ × ℝ) (n : ℝ × ℝ)
    (hS : IsOpen S) (hp₀ : (p₀, 0) ∈ S)
    (hσ : ContDiffOn ℝ ∞ (fun q : Q × ℝ ↦ σ q.1 q.2) S)
    (htrans : (deriv (σ p₀) 0).1 * n.2 - (deriv (σ p₀) 0).2 * n.1 ≠ 0)
    (U W : Set (Q × (ℝ × ℝ))) (hU : IsOpen U) (hW : IsOpen W)
    (hbU : (p₀, (0, 0)) ∈ U) (hbW : (p₀, σ p₀ 0) ∈ W) :
    let H : Q × (ℝ × ℝ) → Q × (ℝ × ℝ) :=
      fun q ↦ (q.1, σ q.1 q.2.1 + q.2.2 • n)
    ∃ (V : Set Q) (ρ : ℝ)
      (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × (ℝ × ℝ))),
      let N := e.target
      let κ : Q → (ℝ × ℝ) → ℝ := fun p z ↦ (e.symm (p, z)).2.1
      let ψ : Q → (ℝ × ℝ) → ℝ := fun p z ↦ (e.symm (p, z)).2.2
      IsOpen V ∧ p₀ ∈ V ∧ 0 < ρ ∧
      e.source = V ×ˢ (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) ∧
      e.source ⊆ U ∧ N ⊆ W ∧ IsOpen N ∧ (p₀, σ p₀ 0) ∈ N ∧
      (∀ q ∈ e.source, e q = H q) ∧
      (∀ p ∈ V, ∀ y ∈ Ioo (-ρ) ρ, (p, y) ∈ S) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm N ∧
      ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ κ q.1 q.2) N ∧
      ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ ψ q.1 q.2) N ∧
      (∀ p : Q, ∀ z : ℝ × ℝ, (p, z) ∈ N →
        e.symm (p, z) = (p, (κ p z, ψ p z))) ∧
      (∀ p ∈ V, ∀ y ∈ Ioo (-ρ) ρ, ∀ r ∈ Ioo (-ρ) ρ,
        (p, σ p y + r • n) ∈ N ∧
        κ p (σ p y + r • n) = y ∧ ψ p (σ p y + r • n) = r) ∧
      (∀ p : Q, ∀ z : ℝ × ℝ, (p, z) ∈ N →
        (ψ p z = 0 ↔ z = σ p (κ p z)) ∧ |κ p z| < ρ) ∧
      (∀ p : Q, ∀ z : ℝ × ℝ, (p, z) ∈ N → fderiv ℝ (ψ p) z n = 1) ∧
      (∀ p ∈ V, ∀ y ∈ Ioo (-ρ) ρ,
        fderiv ℝ (ψ p) (σ p y) (deriv (σ p) y) = 0) ∧
      (∀ p ∈ V, ∀ y ∈ Ioo (-ρ) ρ,
        (deriv (σ p) y).1 * n.2 - (deriv (σ p) y).2 * n.1 ≠ 0) := by
  classical
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  dsimp only
  -- The augmented derivative keeps the parameter block and both spatial columns.
  let s : Q × ℝ → ℝ × ℝ := fun q ↦ σ q.1 q.2
  let H : Q × (ℝ × ℝ) → Q × (ℝ × ℝ) :=
    fun q ↦ (q.1, σ q.1 q.2.1 + q.2.2 • n)
  let π : Q × (ℝ × ℝ) →L[ℝ] Q × ℝ :=
    (ContinuousLinearMap.fst ℝ Q (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Q (ℝ × ℝ)))
  let Rr : Q × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Q (ℝ × ℝ))
  let D (q : Q × (ℝ × ℝ)) : Q × (ℝ × ℝ) →L[ℝ] Q × (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ Q (ℝ × ℝ)).prod
      ((fderiv ℝ s (π q)).comp π + Rr.smulRight n)
  let a : Q × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ s q (0, 1)
  let Δ : Q × ℝ → ℝ := fun q ↦ (a q).1 * n.2 - (a q).2 * n.1
  have hs (q) (hq : q ∈ S) : HasFDerivAt s (fderiv ℝ s q) q :=
    ((hσ.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have ha (p : Q) (y : ℝ) (hpy : (p, y) ∈ S) : a (p, y) = deriv (σ p) y := by
    have h := (hs (p, y) hpy).comp y (hasFDerivAt_prodMk_right p y)
    simpa [a, s, Function.comp_def] using h.hasDerivAt.deriv.symm
  have hH (q) (hq : π q ∈ S) : ContDiffAt ℝ ∞ H q :=
    contDiffAt_fst.prodMk
      (((hσ.contDiffAt (hS.mem_nhds hq)).comp q π.contDiff.contDiffAt).add
        ((contDiffAt_snd.snd).smul contDiffAt_const))
  have hD (q) (hq : π q ∈ S) : HasFDerivAt H (D q) q :=
    hasFDerivAt_fst.prodMk
      (((hs (π q) hq).comp q π.hasFDerivAt).add (Rr.hasFDerivAt.smul_const n))
  have hE (q) (hd : Δ (π q) ≠ 0) :
      ∃ A : (Q × (ℝ × ℝ)) ≃L[ℝ] (Q × (ℝ × ℝ)), (A : _ →L[ℝ] _) = D q :=
    augmentedDerivativeEquiv (D q) (fderiv ℝ s (π q)) n (fun _ ↦ rfl) hd
  have hac : ContinuousOn a S :=
    (hσ.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const
  have hΔ : ContinuousOn Δ S := (hac.fst.mul_const _).sub (hac.snd.mul_const _)
  let G := S ∩ Δ ⁻¹' {d : ℝ | d ≠ 0}
  have hG : IsOpen G := hΔ.isOpen_inter_preimage hS isOpen_ne
  have hbG : (p₀, 0) ∈ G := ⟨hp₀, by simpa [Δ, ha p₀ 0 hp₀] using htrans⟩
  let b : Q × (ℝ × ℝ) := (p₀, (0, 0))
  obtain ⟨A, hA⟩ := hE b hbG.2
  have hbH := hH b hp₀
  have hbD : HasFDerivAt H (A : _ →L[ℝ] _) b := hA ▸ hD b hp₀
  let e₀ := hbH.toOpenPartialHomeomorph H hbD (by simp)
  have hb₀ : b ∈ e₀.source := hbH.mem_toOpenPartialHomeomorph_source hbD (by simp)
  -- Restrict the inverse chart to one product inside both prescribed neighborhoods.
  let O := (e₀.source ∩ e₀ ⁻¹' W) ∩ (π ⁻¹' G ∩ U)
  have hO : IsOpen O :=
    (e₀.isOpen_inter_preimage hW).inter ((hG.preimage π.continuous).inter hU)
  have hbO : b ∈ O := ⟨⟨hb₀, by simpa [e₀, H, b] using hbW⟩, hbG, hbU⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO b hbO
  let V := Metric.ball p₀ ρ
  let R := V ×ˢ (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ)
  have hR : IsOpen R := Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hRO : R ⊆ O := by
    intro q hq
    apply hball
    change dist q b < ρ
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨hq.1, by simpa [b, Real.dist_eq, abs_lt] using hq.2.1,
      by simpa [b, Real.dist_eq, abs_lt] using hq.2.2⟩
  let e := e₀.restrOpen R hR
  have heR : e.source = R := inter_eq_right.mpr (fun q hq ↦ (hRO hq).1.1)
  have heG (q) (hq : q ∈ e.source) : π q ∈ G := (hRO (heR ▸ hq)).2.1
  have heSmooth : ContDiffOn ℝ ∞ e e.source :=
    fun q hq ↦ (hH q (heG q hq).1).contDiffWithinAt
  have hiSmooth : ContDiffOn ℝ ∞ e.symm e.target := by
    intro z hz
    have hq := heG (e.symm z) (e.map_target hz)
    obtain ⟨A, hA⟩ := hE (e.symm z) hq.2
    exact (e.contDiffAt_symm hz (hA ▸ hD _ hq.1) (hH _ hq.1)).contDiffWithinAt
  let κ : Q → (ℝ × ℝ) → ℝ := fun p z ↦ (e.symm (p, z)).2.1
  let ψ : Q → (ℝ × ℝ) → ℝ := fun p z ↦ (e.symm (p, z)).2.2
  let Ψ : Q × (ℝ × ℝ) → ℝ := fun q ↦ ψ q.1 q.2
  have hκ : ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℝ) ↦ κ q.1 q.2) e.target :=
    hiSmooth.snd.fst
  have hψ : ContDiffOn ℝ ∞ Ψ e.target := hiSmooth.snd.snd
  have hpres (p) (z) (hz : (p, z) ∈ e.target) :
      e.symm (p, z) = (p, (κ p z, ψ p z)) := by
    have hp : (e.symm (p, z)).1 = p := congrArg Prod.fst (e.right_inv hz)
    exact Prod.ext hp rfl
  have hcoords (p) (hp : p ∈ V) (y) (hy : y ∈ Ioo (-ρ) ρ)
      (r) (hr : r ∈ Ioo (-ρ) ρ) :
      (p, σ p y + r • n) ∈ e.target ∧
        κ p (σ p y + r • n) = y ∧ ψ p (σ p y + r • n) = r := by
    have hq : (p, (y, r)) ∈ e.source := heR ▸ ⟨hp, hy, hr⟩
    exact ⟨e.map_source hq, congrArg (fun q ↦ q.2.1) (e.left_inv hq),
      congrArg (fun q ↦ q.2.2) (e.left_inv hq)⟩
  have hzero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_neg_of_pos hρ, hρ⟩
  have hsection (p) (z) (hz : (p, z) ∈ e.target) :
      (ψ p z = 0 ↔ z = σ p (κ p z)) ∧ |κ p z| < ρ := by
    have hm := e.map_target hz
    rw [heR, hpres p z hz] at hm
    have hrepr : σ p (κ p z) + ψ p z • n = z := by
      have ht := e.right_inv hz
      rw [hpres p z hz] at ht
      exact congrArg Prod.snd ht
    refine ⟨⟨?_, ?_⟩, abs_lt.mpr hm.2.1⟩
    · intro h
      simpa [h] using hrepr.symm
    · intro h
      have hc := (hcoords p hm.1 (κ p z) hm.2.1 0 hzero).2.2
      simpa only [zero_smul, add_zero, ← h] using hc
  -- Differentiate the inverse coordinate identity on the open source, then fix p.
  have hchain (q) (hq : q ∈ e.source) (v : Q × (ℝ × ℝ)) :
      fderiv ℝ Ψ (H q) (D q v) = v.2.2 := by
    have hdiff := (hψ.contDiffAt (e.open_target.mem_nhds (e.map_source hq))).differentiableAt
      (by simp)
    have hc := hdiff.hasFDerivAt.comp q (hD q (heG q hq).1)
    have heq : (fun x ↦ Ψ (H x)) =ᶠ[nhds q] Rr := by
      filter_upwards [e.open_source.mem_nhds hq] with x hx
      exact congrArg (fun u ↦ u.2.2) (e.left_inv hx)
    have hr := Rr.hasFDerivAt.congr_of_eventuallyEq heq
    exact congrArg (fun L : (Q × (ℝ × ℝ)) →L[ℝ] ℝ ↦ L v) (hc.unique hr)
  have hspatial (p) (z) (hz : (p, z) ∈ e.target) (v : ℝ × ℝ) :
      fderiv ℝ (ψ p) z v = fderiv ℝ Ψ (p, z) (0, v) := by
    have hd := (hψ.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt
      (by simp)
    have hc := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
    change fderiv ℝ (Ψ ∘ Prod.mk p) z v = _
    rw [hc.fderiv]
    rfl
  have hnormal (q) (hq : q ∈ e.source) :
      fderiv ℝ (ψ q.1) (H q).2 n = 1 := by
    rw [hspatial q.1 (H q).2 (e.map_source hq)]
    simpa [D, π, Rr, H, ← Prod.zero_eq_mk] using hchain q hq (0, (0, 1))
  have hnormalAll (p) (z) (hz : (p, z) ∈ e.target) :
      fderiv ℝ (ψ p) z n = 1 := by
    have h := hnormal (e.symm (p, z)) (e.map_target hz)
    have hp := congrArg Prod.fst (hpres p z hz)
    have hright : H (e.symm (p, z)) = (p, z) := e.right_inv hz
    simpa only [hp, hright] using h
  have htangent (p) (hp : p ∈ V) (y) (hy : y ∈ Ioo (-ρ) ρ) :
      fderiv ℝ (ψ p) (σ p y) (deriv (σ p) y) = 0 := by
    have hq : (p, (y, 0)) ∈ e.source := heR ▸ ⟨hp, hy, hzero⟩
    have hz : (p, σ p y) ∈ e.target := by
      simpa using (hcoords p hp y hy 0 hzero).1
    rw [hspatial p (σ p y) hz]
    have h := hchain (p, (y, 0)) hq (0, (1, 0))
    have hay := ha p y (heG (p, (y, 0)) hq).1
    simpa [D, π, Rr, H, ← hay, a] using h
  refine ⟨V, ρ, e, Metric.isOpen_ball, Metric.mem_ball_self hρ, hρ, heR,
    ?_, ?_, e.open_target, ?_, (fun _ _ ↦ rfl), ?_, heSmooth, hiSmooth,
    hκ, hψ, hpres, hcoords, hsection, hnormalAll, htangent, ?_⟩
  · intro q hq
    exact (hRO (heR ▸ hq)).2.2
  · intro z hz
    have hq := hRO (heR ▸ e.map_target hz)
    have hw := hq.1.2
    change e (e.symm z) ∈ W at hw
    simpa only [e.right_inv hz] using hw
  · simpa using (hcoords p₀ (Metric.mem_ball_self hρ) 0 hzero 0 hzero).1
  · intro p hp y hy
    exact (heG (p, (y, 0)) (heR ▸ ⟨hp, hy, hzero⟩)).1
  · intro p hp y hy
    have hg := heG (p, (y, 0)) (heR ▸ ⟨hp, hy, hzero⟩)
    simpa [Δ, π, ha p y hg.1] using hg.2

end Hilbert16
