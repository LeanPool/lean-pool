/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.SmoothMixedVariations

/-! # Variation identities for a supplied smooth nonautonomous solution family
Source: §2.4, lines 265–274; DAG node `G09D_SmoothSolutionVariations`.
This theorem differentiates a supplied family; no flow existence is assumed as a conclusion.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

private theorem linear_variations_agree
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (hJ : IsOpen J) (hJinterval : OrdConnected J) (start : ℝ) (hsJ : start ∈ J)
    (A : ℝ → E →L[ℝ] E) (hcoef : ContDiffOn ℝ 1 A J)
    (Y Z : ℝ → E)
    (hYode : ∀ t ∈ J, HasDerivAt Y (A t (Y t)) t)
    (hZode : ∀ t ∈ J, HasDerivAt Z (A t (Z t)) t) (hstart : Y start = Z start) :
    ∀ t ∈ J, Y t = Z t := by
  let O : Set (ℝ × E) := J ×ˢ univ
  let X : ℝ × E → ℝ × E := fun z ↦ (1, A z.1 z.2)
  have hO : IsOpen O := hJ.prod isOpen_univ
  have hX : ContDiffOn ℝ 1 X O :=
    contDiffOn_const.prodMk
      ((hcoef.comp (s := O) contDiffOn_fst (fun _ hz ↦ hz.1)).clm_apply contDiffOn_snd)
  have hu : ContinuousOn (fun t ↦ (t, Y t)) J :=
    continuousOn_id.prodMk (fun t ht ↦ (hYode t ht).continuousAt.continuousWithinAt)
  have hv : ContinuousOn (fun t ↦ (t, Z t)) J :=
    continuousOn_id.prodMk (fun t ht ↦ (hZode t ht).continuousAt.continuousWithinAt)
  have heq := continuousEndpointUniqueness O X hO hX J hJinterval start hsJ
    (fun t ↦ (t, Y t)) (fun t ↦ (t, Z t)) hu hv
    (fun t ht ↦ ⟨ht, mem_univ _⟩) (fun t ht ↦ ⟨ht, mem_univ _⟩)
    (fun t ht ↦ HasDerivAt.prodMk (hasDerivAt_id t) (hYode t (interior_subset ht)))
    (fun t ht ↦ HasDerivAt.prodMk (hasDerivAt_id t) (hZode t (interior_subset ht)))
    (congrArg (fun value ↦ (start, value)) hstart)
  intro t ht
  exact congrArg Prod.snd (heq ht)

private theorem solutionParameterVariation
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (Q × ℝ × E)) (F : Q → ℝ → E → E)
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : Q × ℝ × E ↦ F z.1 z.2.1 z.2.2) Ω)
    (W : Set (Q × ℝ × E)) (J : Set ℝ) (Φ : (Q × ℝ × E) → ℝ → E)
    (hJ : IsOpen J)
    (hinit : ∀ d ∈ W, Φ d d.2.1 = d.2.2)
    (hmaps : ∀ d ∈ W, ∀ t ∈ J, (d.1, t, Φ d t) ∈ Ω)
    (hode : ∀ d ∈ W, ∀ t ∈ J, HasDerivAt (Φ d) (F d.1 t (Φ d t)) t)
    (V : Set (Q × ℝ)) (init : ℝ → Q → E) (hV : IsOpen V)
    (hVW : ∀ ps ∈ V, (ps.1, ps.2, init ps.2 ps.1) ∈ W)
    (hψ : ContDiffOn ℝ ∞
      (fun z : (Q × ℝ) × ℝ ↦ Φ (z.1.1, z.1.2, init z.1.2 z.1.1) z.2) (V ×ˢ J))
    (ps : Q × ℝ) (hps : ps ∈ V) :
    let Ψ : Q → ℝ → ℝ → E := fun p s t ↦ Φ (p, s, init s p) t
    ∀ v : Q,
      let Z : ℝ → E := fun t ↦ (fderiv ℝ (fun p ↦ Ψ p ps.2 t) ps.1) v
      Z ps.2 = (fderiv ℝ (init ps.2) ps.1) v ∧
        ∀ t ∈ J, HasDerivAt Z
          ((fderiv ℝ (F ps.1 t) (Ψ ps.1 ps.2 t)) (Z t) +
            (fderiv ℝ (fun p ↦ F p t (Ψ ps.1 ps.2 t)) ps.1) v) t := by
  dsimp only
  have hd := hVW ps hps
  intro v
  let U : Set Q := {p | (p, ps.2) ∈ V}
  have hU : IsOpen U := hV.preimage (continuous_id.prodMk continuous_const)
  have hp : ps.1 ∈ U := hps
  have hsmooth : ContDiffOn ℝ ∞
      (fun z : Q × ℝ ↦ Φ (z.1, ps.2, init ps.2 z.1) z.2) (U ×ˢ J) :=
    hψ.comp ((contDiffOn_fst.prodMk contDiffOn_const).prodMk contDiffOn_snd)
      (fun z hz ↦ ⟨hz.1, hz.2⟩)
  constructor
  · apply congrArg (fun L : Q →L[ℝ] E ↦ L v)
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hp] with p hp
    exact hinit _ (hVW _ hp)
  · intro t ht
    let f : Q → E := fun p ↦ Φ (p, ps.2, init ps.2 p) t
    have hf : DifferentiableAt ℝ f ps.1 := by
      have htmp := (((hsmooth.contDiffAt (x := (ps.1, t))
        ((hU.prod hJ).mem_nhds ⟨hp, ht⟩)).differentiableAt (by simp)).hasFDerivAt.comp
        ps.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) ps.1 t)).differentiableAt
      exact htmp
    have hfield := ((hF.contDiffAt (hΩ.mem_nhds (hmaps _ hd t ht))).differentiableAt
      (by simp)).hasFDerivAt
    have hDx := hfield.comp (f ps.1)
      ((hasFDerivAt_const (𝕜 := ℝ) ps.1 (f ps.1)).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) t (f ps.1)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (f ps.1))))
    have hDp := hfield.comp ps.1
      ((hasFDerivAt_id (𝕜 := ℝ) ps.1).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) t ps.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) (f ps.1) ps.1)))
    have hcomp := hfield.comp ps.1
      ((hasFDerivAt_id (𝕜 := ℝ) ps.1).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) t ps.1).prodMk hf.hasFDerivAt))
    have hg : HasFDerivAt (fun p ↦ F p t (f p))
        ((fderiv ℝ (F ps.1 t) (f ps.1)).comp (fderiv ℝ f ps.1) +
          fderiv ℝ (fun p ↦ F p t (f ps.1)) ps.1) ps.1 := by
      convert hcomp using 1
      · rfl
      ext w
      dsimp only [Function.comp_def, id_eq] at hDx hDp
      rw [hDx.fderiv, hDp.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        zero_apply]
      rw [← map_add]
      simp
    have htvar := smoothTimeParameterDerivative U J hU hJ
      (fun p t ↦ Φ (p, ps.2, init ps.2 p) t)
      (fun p t ↦ F p t (Φ (p, ps.2, init ps.2 p) t)) hsmooth
      (fun p hp u hu ↦ hode _ (hVW _ hp) u hu) ps.1 hp t ht _ hg
    simpa [f] using htvar.clm_apply (hasDerivAt_const t v)

/-- State, parameter and moving-initial-time variations of any supplied smooth solution family.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 265–274;
coord/PROOF_ROUTE.md, Section 2 item 4. This expands the omitted smooth ODE argument.

Proof:

1. Use local derivatives on the open solution domain. The product W times J is open. Therefore the
joint smoothness of Phi gives ordinary smooth Frechet derivatives and every coordinate slice
derivative on that domain. For each admissible smooth initial graph init on the open V, compose
(p,s,t) mapped to ((p,s,init(s,p)),t) with Phi; the supplied membership condition verifies its
domain. The resulting Psi is jointly smooth and satisfies the same time ODE. Every following
differentiation is local inside these open sets, so arbitrary total extensions outside them play
no role.

2. Differentiate the ODE and commute time with initial-state differentiation. For fixed d=(p,s,x),
differentiate partial_t Phi(d,t)=F(p,t,Phi(d,t)) in the initial state x. Symmetry of the second
Frechet derivative exchanges the state and observation-time directions. The chain rule gives Jx
prime(t)=D_x F(p,t,Phi(d,t)) composed with Jx(t), as an operator-valued identity, since evaluation
on every vector agrees. The identity Phi(p,s,x,s)=x holds on an open neighborhood of x at fixed
(p,s); differentiating it gives Jx(s)=Id.

3. Obtain parameter variations of every initial graph. Fix (p,s) in V and a parameter direction v.
Differentiate the time ODE for Psi in direction v, keeping s and t fixed, and commute the
derivatives by second-derivative symmetry. This gives Z prime=D_x F times Z plus D_p F applied to
v. At t=s, the local identity Psi(p,s,s)=init(s,p), differentiated in p with s fixed, gives
Z(s)=D_p init(s,p) applied to v. Joint smoothness justifies all operator and vector derivatives.

4. Separate the two derivatives at the initial-time diagonal. Fix p. The local diagonal identity
Psi(p,s,s)=init(s,p) has total s-derivative deriv(init(.,p))(s). The two-variable chain rule
separates it into partial_initial_s Psi plus partial_observation_t Psi. The latter equals
F(p,s,init(s,p)) by the ODE. Thus the initial-time partial derivative at observation time s is
init_s-F(p,s,init), while the total diagonal derivative is init_s. These are distinct assertions
even for the constant field F=1.

5. Propagate the initial-time derivative to every observation time. Keep p,s fixed and set
A(t)=D_x F(p,t,Psi(p,s,t)). Differentiating the ODE with respect to the initial time s, with
observation time held fixed, gives that Y(t)=partial_s Psi(p,s,t) solves Y prime=A(t)Y. There is
no extra time derivative of F because its displayed time t is fixed in this differentiation. Let
v0=init_s-F(p,s,init). The curve Jx(t)v0, with x=init(s,p), solves the same homogeneous equation
by step 2 and has the same initial value v0 by step 4. A is smooth on J by open-domain smooth
derivatives and composition. On J times E apply ContinuousEndpointUniqueness to the autonomous
linear field (t,z) mapped to (1,A(t)z), and the two augmented curves. This identifies Y(t)=Jx(t)v0
for all t in J, proving the moving-initial-time formula. All data and functions in this argument
are supplied; it asserts no existence of an ODE flow.
-/
theorem smoothSolutionVariations
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (Q × ℝ × E)) (F : Q → ℝ → E → E)
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : Q × ℝ × E ↦ F z.1 z.2.1 z.2.2) Ω)
    (W : Set (Q × ℝ × E)) (J : Set ℝ) (Φ : (Q × ℝ × E) → ℝ → E)
    (hW : IsOpen W) (hJ : IsOpen J) (hJinterval : OrdConnected J)
    (htime : ∀ d ∈ W, d.2.1 ∈ J)
    (hΦ : ContDiffOn ℝ ∞ (fun z : (Q × ℝ × E) × ℝ ↦ Φ z.1 z.2) (W ×ˢ J))
    (hinit : ∀ d ∈ W, Φ d d.2.1 = d.2.2)
    (hmaps : ∀ d ∈ W, ∀ t ∈ J, (d.1, t, Φ d t) ∈ Ω)
    (hode : ∀ d ∈ W, ∀ t ∈ J, HasDerivAt (Φ d) (F d.1 t (Φ d t)) t) :
      (∀ d ∈ W,
        let Jx : ℝ → (E →L[ℝ] E) :=
          fun t ↦ fderiv ℝ (fun x ↦ Φ (d.1, d.2.1, x) t) d.2.2
        Jx d.2.1 = ContinuousLinearMap.id ℝ E ∧
          ∀ t ∈ J, HasDerivAt Jx
            ((fderiv ℝ (F d.1 t) (Φ d t)).comp (Jx t)) t) ∧
      (∀ (V : Set (Q × ℝ)) (init : ℝ → Q → E), IsOpen V →
        ContDiffOn ℝ ∞ (fun ps : Q × ℝ ↦ init ps.2 ps.1) V →
        (∀ ps ∈ V, (ps.1, ps.2, init ps.2 ps.1) ∈ W) →
        let Ψ : Q → ℝ → ℝ → E := fun p s t ↦ Φ (p, s, init s p) t
        ContDiffOn ℝ ∞
          (fun z : (Q × ℝ) × ℝ ↦ Ψ z.1.1 z.1.2 z.2) (V ×ˢ J) ∧
        ∀ ps ∈ V,
          (∀ v : Q,
            let Z : ℝ → E :=
              fun t ↦ (fderiv ℝ (fun p ↦ Ψ p ps.2 t) ps.1) v
            Z ps.2 = (fderiv ℝ (init ps.2) ps.1) v ∧
              ∀ t ∈ J, HasDerivAt Z
                ((fderiv ℝ (F ps.1 t) (Ψ ps.1 ps.2 t)) (Z t) +
                  (fderiv ℝ (fun p ↦ F p t (Ψ ps.1 ps.2 t)) ps.1) v) t) ∧
          (∀ t ∈ J, HasDerivAt (fun s ↦ Ψ ps.1 s t)
            ((fderiv ℝ (fun x ↦ Φ (ps.1, ps.2, x) t) (init ps.2 ps.1))
              (deriv (fun s ↦ init s ps.1) ps.2 -
                F ps.1 ps.2 (init ps.2 ps.1))) ps.2) ∧
          HasDerivAt (fun s ↦ Ψ ps.1 s ps.2)
            (deriv (fun s ↦ init s ps.1) ps.2 -
              F ps.1 ps.2 (init ps.2 ps.1)) ps.2 ∧
          HasDerivAt (fun s ↦ Ψ ps.1 s s)
            (deriv (fun s ↦ init s ps.1) ps.2) ps.2) := by
  have hstate : ∀ d ∈ W,
      let Jx := fun t ↦ fderiv ℝ (fun x ↦ Φ (d.1, d.2.1, x) t) d.2.2
      Jx d.2.1 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ J, HasDerivAt Jx
        ((fderiv ℝ (F d.1 t) (Φ d t)).comp (Jx t)) t := by
    intro d hd
    dsimp only
    let U : Set E := {x | (d.1, d.2.1, x) ∈ W}
    have hU : IsOpen U := hW.preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hx : d.2.2 ∈ U := hd
    have hslice : ContDiffOn ℝ ∞
        (fun z : E × ℝ ↦ Φ (d.1, d.2.1, z.1) z.2) (U ×ˢ J) :=
      hΦ.comp (contDiffOn_const.prodMk
        (contDiffOn_const.prodMk contDiffOn_fst) |>.prodMk contDiffOn_snd)
        (fun z hz ↦ ⟨hz.1, hz.2⟩)
    constructor
    · have he : (fun x ↦ Φ (d.1, d.2.1, x) d.2.1) =ᶠ[nhds d.2.2] id := by
        filter_upwards [hU.mem_nhds hx] with x hx
        exact hinit _ hx
      exact he.fderiv_eq.trans (fderiv_id (𝕜 := ℝ))
    · intro t ht
      have hs := (hslice.contDiffAt (x := (d.2.2, t))
        ((hU.prod hJ).mem_nhds ⟨hx, ht⟩)).differentiableAt (by simp)
      have hsx := hs.hasFDerivAt.comp d.2.2
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) d.2.2 t)
      have hFt' : DifferentiableAt ℝ (F d.1 t) (Φ d t) := by
        exact ((hF.contDiffAt (hΩ.mem_nhds (hmaps d hd t ht))).comp (Φ d t)
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
          (by simp)
      exact smoothTimeParameterDerivative U J hU hJ
        (fun x t ↦ Φ (d.1, d.2.1, x) t)
        (fun x t ↦ F d.1 t (Φ (d.1, d.2.1, x) t)) hslice
        (fun x hx u hu ↦ hode _ hx u hu) d.2.2 hx t ht _
        (hFt'.hasFDerivAt.comp d.2.2 hsx.differentiableAt.hasFDerivAt)
  refine ⟨hstate, ?_⟩
  intro V init hV hi hVW
  dsimp only
  have hψ : ContDiffOn ℝ ∞
      (fun z : (Q × ℝ) × ℝ ↦ Φ (z.1.1, z.1.2, init z.1.2 z.1.1) z.2)
      (V ×ˢ J) := by
    apply hΦ.comp
      ((contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk
        (hi.comp (s := V ×ˢ J) contDiffOn_fst (fun _ hz ↦ hz.1)))).prodMk contDiffOn_snd)
    intro z hz
    exact ⟨hVW _ hz.1, hz.2⟩
  refine ⟨hψ, ?_⟩
  intro ps hps
  have hd := hVW ps hps
  have hsJ := htime _ hd
  constructor
  · exact solutionParameterVariation Ω F hΩ hF W J Φ hJ hinit hmaps hode
      V init hV hVW hψ ps hps
  · let U : Set ℝ := {s | (ps.1, s) ∈ V}
    let ψ : ℝ → ℝ → E := fun s t ↦ Φ (ps.1, s, init s ps.1) t
    let j : ℝ → E := fun s ↦ init s ps.1
    let x₀ : E := init ps.2 ps.1
    let v₀ : E := deriv j ps.2 - F ps.1 ps.2 x₀
    let Y : ℝ → E := fun t ↦ deriv (fun s ↦ ψ s t) ps.2
    let A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (F ps.1 t) (ψ ps.2 t)
    let K : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun x ↦ Φ (ps.1, ps.2, x) t) x₀
    have hU : IsOpen U := hV.preimage (continuous_const.prodMk continuous_id)
    have hsU : ps.2 ∈ U := hps
    have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ ψ z.1 z.2) (U ×ˢ J) :=
      hψ.comp ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
        (fun z hz ↦ ⟨hz.1, hz.2⟩)
    have hj : ContDiffOn ℝ ∞ j U :=
      hi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs ↦ hs)
    have hdj : HasDerivAt j (deriv j ps.2) ps.2 :=
      ((hj.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt
    have hdiagEq : (fun s ↦ ψ s s) =ᶠ[nhds ps.2] j := by
      filter_upwards [hU.mem_nhds hsU] with s hs
      exact hinit _ (hVW _ hs)
    have hdiag : HasDerivAt (fun s ↦ ψ s s) (deriv j ps.2) ps.2 :=
      hdj.congr_of_eventuallyEq hdiagEq
    have hslice : ∀ t ∈ J, HasDerivAt (fun s ↦ ψ s t) (Y t) ps.2 := by
      intro t ht
      have h := ((hsm.contDiffAt (x := (ps.2, t))
        ((hU.prod hJ).mem_nhds ⟨hsU, ht⟩)).differentiableAt (by simp)).hasFDerivAt
      exact (h.comp_hasDerivAt ps.2
        ((hasDerivAt_id ps.2).prodMk (hasDerivAt_const ps.2 t))).differentiableAt.hasDerivAt
    have hYinit : Y ps.2 = v₀ := by
      have h := ((hsm.contDiffAt (x := (ps.2, ps.2))
        ((hU.prod hJ).mem_nhds ⟨hsU, hsJ⟩)).differentiableAt (by simp)).hasFDerivAt
      have h₁a := h.comp_hasDerivAt (f := fun s ↦ (s, ps.2)) ps.2
        ((hasDerivAt_id ps.2).prodMk (hasDerivAt_const ps.2 ps.2))
      have h₁ := h₁a.unique (hslice ps.2 hsJ)
      have h₂a := h.comp_hasDerivAt ps.2
        ((hasDerivAt_const ps.2 ps.2).prodMk (hasDerivAt_id ps.2))
      have h₂ := h₂a.unique (hode _ hd ps.2 hsJ)
      have h₃a := h.comp_hasDerivAt (f := fun s ↦ (s, s)) ps.2
        ((hasDerivAt_id ps.2).prodMk (hasDerivAt_id ps.2))
      have h₃ := h₃a.unique hdiag
      have hadd : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by simp
      rw [hadd, map_add, h₁, h₂] at h₃
      dsimp only [v₀]
      rw [hinit _ hd] at h₃
      exact eq_sub_iff_add_eq.mpr h₃
    have hYode : ∀ t ∈ J, HasDerivAt Y (A t (Y t)) t := by
      intro t ht
      have hf := ((hsm.contDiffAt (x := (ps.2, t))
        ((hU.prod hJ).mem_nhds ⟨hsU, ht⟩)).differentiableAt (by simp)).hasFDerivAt.comp
          ps.2 (hasFDerivAt_prodMk_left (𝕜 := ℝ) ps.2 t)
      have hFt : DifferentiableAt ℝ (F ps.1 t) (ψ ps.2 t) :=
        ((hF.contDiffAt (hΩ.mem_nhds (hmaps _ hd t ht))).comp (ψ ps.2 t)
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
          (by simp)
      have hvar := smoothTimeParameterDerivative U J hU hJ ψ
        (fun s t ↦ F ps.1 t (ψ s t)) hsm
        (fun s hs u hu ↦ hode _ (hVW _ hs) u hu) ps.2 hsU t ht _
        (hFt.hasFDerivAt.comp ps.2 hf.differentiableAt.hasFDerivAt)
      simpa [Y, A, Function.comp_def] using hvar.clm_apply (hasDerivAt_const t 1)
    have hKode : ∀ t ∈ J, HasDerivAt (fun u ↦ K u v₀) (A t (K t v₀)) t := by
      intro t ht
      simpa [K, A, ψ, x₀] using
        ((hstate _ hd).2 t ht).clm_apply (hasDerivAt_const t v₀)
    have hKinit : K ps.2 v₀ = v₀ := by
      have h := (hstate _ hd).1
      change K ps.2 = ContinuousLinearMap.id ℝ E at h
      rw [h]
      rfl
    have hcoef : ContDiffOn ℝ 1 A J := by
      let i : E →L[ℝ] Q × ℝ × E :=
        (0 : E →L[ℝ] Q).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))
      have hpath : ContDiffOn ℝ ∞ (fun t ↦ (ps.1, t, ψ ps.2 t)) J :=
        contDiffOn_const.prodMk (contDiffOn_id.prodMk
          (hsm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun t ht ↦ ⟨hsU, ht⟩)))
      have hD := (hF.fderiv_of_isOpen hΩ (m := 1) (by simp)).comp
        (hpath.of_le (by simp)) (fun t ht ↦ hmaps _ hd t ht)
      have hcomp := hD.clm_comp (contDiffOn_const (c := i))
      apply hcomp.congr
      intro t ht
      have hfield := ((hF.contDiffAt (hΩ.mem_nhds (hmaps _ hd t ht))).differentiableAt
        (by simp)).hasFDerivAt
      have h := hfield.comp (ψ ps.2 t)
        ((hasFDerivAt_const (𝕜 := ℝ) ps.1 (ψ ps.2 t)).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) t (ψ ps.2 t)).prodMk
            (hasFDerivAt_id (𝕜 := ℝ) (ψ ps.2 t))))
      exact h.fderiv
    have hprop := linear_variations_agree J hJ hJinterval ps.2 hsJ A hcoef
      Y (fun t ↦ K t v₀) hYode hKode (hYinit.trans hKinit.symm)
    refine ⟨?_, ?_, hdiag⟩
    · intro t ht
      exact (hprop t ht) ▸ hslice t ht
    · change HasDerivAt (fun s ↦ ψ s ps.2) v₀ ps.2
      rw [← hYinit]
      exact hslice ps.2 hsJ

end Hilbert16
