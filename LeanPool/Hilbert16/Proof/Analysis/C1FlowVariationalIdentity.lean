/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.ContinuousOn
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import LeanPool.Hilbert16.Proof.Analysis.LocalC1Dependence

/-!
# First variational equation for an arbitrary C¹ solution map

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274
(variational equations and regular transitions); `coord/PROOF_ROUTE.md`, Section 2,
item 4. DAG node: `G09D_C1FlowVariationalIdentity`.

This expands the source's omitted local ODE regularity argument. It transfers the
variational equation of the independently constructed local C¹ map to any supplied
jointly C¹ solution map on its original domain. Only first state derivatives are used;
no smooth-flow bootstrap or mixed second derivative is assumed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Every jointly C¹ local solution map of a C¹ autonomous vector field satisfies
the operator-valued first variational equation and the full differential formula.

Source: §2.4, lines 265–274, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2, item 4; the nine proof steps of
`G09D_C1FlowVariationalIdentity`. The restart argument below is an explicit expansion
of the source's local ODE regularity step.

Here `J t x` is the actual ordinary Frechet derivative `fderiv ℝ (Φ t) x`. The slice
`HasFDerivAt` clause certifies its meaning; continuity is in operator norm, and the
time derivative is an operator-valued `HasDerivAt`. The full differential sends
`(τ,v)` to `τ • X (Φ t x) + J t x v`. All conclusions concern the original product
`(-h,h) × U`, without shrinking it. Total extensions outside this product are arbitrary.

Proof (to be formalized in stage 3):

1. Put `I=(-h,h)`, `D=I×U`, `P(t,x)=Φ(t,x)` and `L(t,x)=fderiv ℝ P (t,x)`.
   The set `D` is open. At every point of `D`, `ContDiffOn.contDiffAt` and
   `ContDiffAt.differentiableAt_one` give `HasFDerivAt P L`. Moreover
   `ContDiffOn.continuousOn_fderiv_of_isOpen` makes `L` continuous on `D`, and
   `ContDiffOn.continuousOn` makes `P` continuous there. Since `h>0`, zero belongs
   to `I`; the initial identity and range hypothesis imply `U ⊆ Ω`.

2. Let `ι : E →L[ℝ] (ℝ × E)` be `v ↦ (0,v)`. For fixed `t∈I`, the affine
   insertion `x ↦ (t,x)` has derivative `ι`. The Frechet chain rule gives the
   slice derivative `L(t,x).comp ι` at each `x∈U`, so uniqueness identifies this
   with `J(t,x)`. Fixed precomposition `B ↦ B.comp ι` is continuous linear, with
   norm bound `‖B.comp ι‖ ≤ ‖B‖ ‖ι‖`; it is represented by
   `(ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip ι`. Thus `J` is jointly
   continuous on `D`. On the open set `U`, `Φ 0` equals the identity. At each
   `x∈U` this is an equality of germs; derivative congruence transfers the identity
   derivative and yields `J(0,x)=Id`.

3. The affine time curve `s ↦ (s,x)` has derivative `(1,0)`. The curve chain rule
   gives derivative `L(t,x)(1,0)` for `s ↦ Φ(s,x)`. Uniqueness with the given ODE
   derivative identifies this with `X(Φ(t,x))`. Write
   `(τ,v)=τ • (1,0)+(0,v)` and apply linearity of `L`, using step 2. This gives
   `L(t,x)(τ,v)=τ • X(Φ(t,x))+J(t,x)v`, the displayed bundled full derivative.

4. Fix any `(t*,x*)∈D` and put `z*=Φ(t*,x*)∈Ω`. Apply
   `Hilbert16.localC1Dependence` at `z*` to the same `E,Ω,X`. It gives `d>0`, an
   open neighborhood `V` of `z*` contained in `Ω`, and a C¹ local solution `θ`
   on `(-d,d)×V`. Its actual derivative `A(s,z)=fderiv ℝ (θ s) z` has the supplied
   slice derivative, `A(0,z)=Id`, and time derivative `DX(θ(s,z)).comp A(s,z)`.
   Choose `δ=min(d,h-|t*|)/2`. Then `δ>0`, `δ<d`, and `|t*|+δ<h`, so `|s|<δ`
   implies `t*+s∈I`. Put `q(x)=Φ(t*,x)` and `W=U ∩ q⁻¹(V)`. The slice is
   continuous on `U` by step 2. `ContinuousOn.isOpen_inter_preimage` shows `W`
   is open; it contains `x*`, lies in `U`, and satisfies `q(W)⊆V`. No global
   continuity of the total representative `q` is needed.

5. Fix any `x∈W`. On `K=(-δ,δ)` compare `p(s)=Φ(t*+s,x)` and `r(s)=θ(s,q(x))`.
   Both are continuous and take values in `Ω`, by step 4 and continuity of the
   solution maps. The given ODE and time translation give `p'=X(p)`, while the
   local theorem gives `r'=X(r)`. At zero both equal `q(x)`. The interval `K`
   is order-connected and contains zero, so `Hilbert16.continuousEndpointUniqueness`
   gives equality for every `s∈K`. Since `x` was arbitrary, the restart identity
   `Φ(t*+s,x)=θ(s,Φ(t*,x))` holds throughout the full open product `K×W`.

6. Fix `s∈K` and `x∈W`. The outer slice `θ s` has derivative `A(s,q(x))`, and
   the inner `q` has derivative `J(t*,x)`. The Frechet chain rule gives derivative
   `A(s,q(x)).comp J(t*,x)` for their composition. Step 5 gives equality with
   `Φ (t*+s)` on all of the open set `W`, so derivative germ congruence and
   uniqueness yield `J(t*+s,x)=A(s,q(x)).comp J(t*,x)`. Equality only along the
   reference trajectory would not suffice for this state differentiation.

7. Fix `x=x*`, set `z=q(x*)` and `J*=J(t*,x*)`, and consider the continuous linear
   map `R(B)=B.comp J*`, represented by `(ContinuousLinearMap.compL ℝ E E E).flip J*`.
   Its norm is bounded by `‖J*‖`, including when `J*` is singular or zero. The
   local theorem already gives the time derivative of `A(s,z)` at zero; its
   initial identities reduce that derivative to `DX(z)`. Apply the curve chain
   rule to `R` and this operator-valued curve. Thus `B(s)=R(A(s,z))` has derivative
   `DX(z).comp J*` at zero. The right factor is fixed throughout this differentiation.

8. By `HasDerivAt.comp_sub_const`, `t ↦ B(t-t*)` has derivative `DX(z).comp J*`
   at `t*`. Step 6 identifies this curve with `t ↦ J(t,x*)` whenever
   `|t-t*|<δ`. This is a full open neighborhood of `t*`, so derivative germ
   congruence transfers the derivative to `J(·,x*)`. This is differentiation in
   operator norm, not merely differentiation after evaluation at individual vectors.

9. The point `(t*,x*)` was arbitrary, so the variational equation holds on all of
   the original product. Combine it with continuity and the initial identity from
   step 2, the slice derivative there, and the full derivative from step 3.
   The auxiliary restart neighborhoods are used only to prove local derivative facts;
   none occurs in the conclusions.

The assumptions allow empty `U`, equilibria, and zero-dimensional `E`. Negative times
and `t*=0` use the same two-sided restart argument. No assertion concerns `t=±h`.
Neither invariance of `U`, invertibility of `J`, nor C² regularity is assumed.
-/
theorem c1FlowVariationalIdentity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (X : E → E) (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (h : ℝ) (U : Set E) (Φ : ℝ → E → E) (hh : 0 < h) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 (fun z : ℝ × E ↦ Φ z.1 z.2) (Ioo (-h) h ×ˢ U))
    (hinit : ∀ x ∈ U, Φ 0 x = x)
    (hrange : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U, Φ t x ∈ Ω)
    (hode : ∀ t ∈ Ioo (-h) h, ∀ x ∈ U,
      HasDerivAt (fun s ↦ Φ s x) (X (Φ t x)) t) :
    let I : Set ℝ := Ioo (-h) h
    let J : ℝ → E → (E →L[ℝ] E) := fun t x ↦ fderiv ℝ (Φ t) x
    (∀ t ∈ I, ∀ x ∈ U, HasFDerivAt (Φ t) (J t x) x) ∧
    ContinuousOn (fun z : ℝ × E ↦ J z.1 z.2) (I ×ˢ U) ∧
    (∀ x ∈ U, J 0 x = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ I, HasDerivAt (fun s ↦ J s x)
        ((fderiv ℝ X (Φ t x)).comp (J t x)) t) ∧
    (∀ t ∈ I, ∀ x ∈ U,
      HasFDerivAt (fun z : ℝ × E ↦ Φ z.1 z.2)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X (Φ t x)) +
          (J t x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x)) := by
  let P : ℝ × E → E := fun z ↦ Φ z.1 z.2
  let D : Set (ℝ × E) := Ioo (-h) h ×ˢ U
  let L := fderiv ℝ P
  let J : ℝ → E → (E →L[ℝ] E) := fun t x ↦ fderiv ℝ (Φ t) x
  change (∀ t ∈ Ioo (-h) h, ∀ x ∈ U, HasFDerivAt (Φ t) (J t x) x) ∧ _
  have hD : IsOpen D := isOpen_Ioo.prod hU
  have hP (t : ℝ) (ht : t ∈ Ioo (-h) h) (x : E) (hx : x ∈ U) :
      HasFDerivAt P (L (t, x)) (t, x) :=
    (hΦ.contDiffAt (hD.mem_nhds ⟨ht, hx⟩)).differentiableAt_one.hasFDerivAt
  have hslice (t : ℝ) (ht : t ∈ Ioo (-h) h) (x : E) (hx : x ∈ U) :
      HasFDerivAt (Φ t) ((L (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (hP t ht x hx).comp x (hasFDerivAt_prodMk_right t x)
  have hJ (t : ℝ) (ht : t ∈ Ioo (-h) h) (x : E) (hx : x ∈ U) :
      J t x = (L (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hslice t ht x hx).fderiv
  have hJderiv (t : ℝ) (ht : t ∈ Ioo (-h) h) (x : E) (hx : x ∈ U) :
      HasFDerivAt (Φ t) (J t x) x := by
    rw [hJ t ht x hx]
    exact hslice t ht x hx
  refine ⟨hJderiv, ?_, ?_, ?_⟩
  · let R := (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)
    have hL : ContinuousOn L D := hΦ.continuousOn_fderiv_of_isOpen hD le_rfl
    exact (R.continuous.comp_continuousOn hL).congr
      (fun z hz ↦ hJ z.1 hz.1 z.2 hz.2)
  · intro x hx
    constructor
    · exact (hJderiv 0 ⟨neg_neg_of_pos hh, hh⟩ x hx).unique
        ((hasFDerivAt_id x).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy ↦ hinit y hy)))
    · intro t ht
      -- Restart through the independent local C¹ construction at the current state.
      obtain ⟨d, V, θ, hd, hV, hzV, _, _, hθinit, _, _, hθslice, _, hθvar, _, hθunique⟩ :=
        localC1Dependence Ω X (Φ t x) hΩ hX (hrange t ht x hx)
      let δ := min d (min (h + t) (h - t)) / 2
      have hδ : 0 < δ := by
        dsimp [δ]
        exact half_pos (lt_min hd (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
      have hδd : δ < d := by
        have := min_le_left d (min (h + t) (h - t))
        dsimp [δ] at *
        linarith
      have hδleft : δ < h + t := by
        have := (min_le_right d (min (h + t) (h - t))).trans (min_le_left _ _)
        dsimp [δ] at *
        linarith
      have hδright : δ < h - t := by
        have := (min_le_right d (min (h + t) (h - t))).trans (min_le_right _ _)
        dsimp [δ] at *
        linarith
      have hsmall (s : ℝ) (hs : s ∈ Ioo (-δ) δ) : s ∈ Ioo (-d) d := by
        constructor <;> linarith [hs.1, hs.2]
      have hshift (s : ℝ) (hs : s ∈ Ioo (-δ) δ) : s + t ∈ Ioo (-h) h := by
        constructor <;> linarith [hs.1, hs.2]
      let W := U ∩ (Φ t) ⁻¹' V
      have hq : ContinuousOn (Φ t) U :=
        fun y hy ↦ (hJderiv t ht y hy).continuousAt.continuousWithinAt
      have hW : IsOpen W := hq.isOpen_inter_preimage hU hV
      have hxW : x ∈ W := ⟨hx, hzV⟩
      have hrestart (s : ℝ) (hs : s ∈ Ioo (-δ) δ) (y : E) (hy : y ∈ W) :
          Φ (s + t) y = θ s (Φ t y) := by
        have hp (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
            HasDerivAt (fun v ↦ Φ (v + t) y) (X (Φ (u + t) y)) u :=
          (hode (u + t) (hshift u hu) y hy.1).comp_add_const u t
        exact hθunique (Φ t y) hy.2 (Ioo (-δ) δ) ordConnected_Ioo
          ⟨neg_neg_of_pos hδ, hδ⟩ (fun u ↦ Φ (u + t) y)
          (fun u hu ↦ (hp u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ hp u (interior_subset hu))
          (fun u hu ↦ hrange (u + t) (hshift u hu) y hy.1)
          (by simp) s ⟨hs, hsmall s hs⟩
      have hJrestart (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
          J (s + t) x = (fderiv ℝ (θ s) (Φ t x)).comp (J t x) := by
        have hc := (hθslice s (hsmall s hs) (Φ t x) hzV).comp x (hJderiv t ht x hx)
        exact (hc.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hW.mem_nhds hxW)
            (fun y hy ↦ hrestart s hs y hy))).fderiv
      let R := (ContinuousLinearMap.compL ℝ E E E).flip (J t x)
      have hA : HasDerivAt (fun s ↦ fderiv ℝ (θ s) (Φ t x))
          (fderiv ℝ X (Φ t x)) 0 := by
        simpa only [hθinit (Φ t x) hzV, (hθvar (Φ t x) hzV).1,
          ContinuousLinearMap.comp_id] using
          (hθvar (Φ t x) hzV).2 0 ⟨neg_neg_of_pos hd, hd⟩
      have hB := R.hasFDerivAt.comp_hasDerivAt 0 hA
      have hBshift : HasDerivAt (fun u ↦ R (fderiv ℝ (θ (u - t)) (Φ t x)))
          (R (fderiv ℝ X (Φ t x))) t :=
        HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using hB)
      apply hBshift.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (show t - δ < t by linarith)
        (show t < t + δ by linarith)] with u hu
      have hs : u - t ∈ Ioo (-δ) δ := by constructor <;> linarith [hu.1, hu.2]
      simpa only [sub_add_cancel, R, J, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply] using hJrestart (u - t) hs
  · intro t ht x hx
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have htime : L (t, x) (1, 0) = X (Φ t x) :=
      ((hP t ht x hx).comp_hasDerivAt (l := P) t hcurve).unique (hode t ht x hx)
    have hfull : L (t, x) =
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (X (Φ t x)) +
          (J t x).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      apply ContinuousLinearMap.ext
      intro v
      have hstate : L (t, x) (0, v.2) = J t x v.2 := by rw [hJ t ht x hx]; rfl
      calc
        L (t, x) v = L (t, x) (v.1 • (1, 0) + (0, v.2)) := by
          congr 1
          ext <;> simp
        _ = v.1 • X (Φ t x) + J t x v.2 := by rw [map_add, map_smul, htime, hstate]
        _ = _ := rfl
    rw [← hfull]
    exact hP t ht x hx

end Hilbert16
