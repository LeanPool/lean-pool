/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import LeanPool.Hilbert16.Proof.Analysis.SmoothRescaledRemainder
public import LeanPool.Hilbert16.Proof.Analysis.CompactCoefficientSuperposition

/-!
# Smooth weighted superposition on the nonnegative half-line

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B1_WeightedSuperposition`.

This is an expansion of the smooth invariant-manifold step omitted by the manuscript,
on the selected parameter-dependent Lyapunov–Perron route. The target is the actual
Banach space of bounded continuous paths, with the real-product max norm and the
path sup norm. No uniform continuity in time or compactness of the half-line is assumed.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Weighted superposition is smooth in the Banach sup norm, with all mixed derivatives.

Source: §2.4, proof of `lem:dulac`, lines 265–267, expanded by the six proof steps of
`G09A2B1_WeightedSuperposition`. This is an analytic obligation on the source route,
not a theorem quoted from the manuscript or a new assumption on the final target.

As in `Hilbert16.weightedPerronOperator`, `hRbounds` encodes every finite mixed
parameter/state bound by the joint iterated derivative. Restricting its slots to
coordinate injections gives the mixed bounds. Conversely, expand each joint input
into its two coordinate components; symmetry of smooth derivatives and the finite
sum of mixed terms bound the joint derivative. The bound depends on the compact
parameter set and derivative order, and includes order zero. This is equivalent
to the original hypothesis, and matches the cutoff construction's interface.

The witness is a total family on `Q`, but its formula, smoothness and uniqueness
are asserted only on `V`. Thus no extension outside `V` is constrained. `B` is an
abbreviation local to the statement for Mathlib's existing bounded-path space.
There are no data definitions with deferred values.

For the mixed derivative, `Fin.append` lists `k` parameter directions `(h i, 0)`
followed by `j` state directions `(0, v i)`. Restricting the genuine joint
`iteratedFDeriv` to these slots represents `D_p^k D_y^j`; the state slots on the
right are evaluated at time `t`. The subtraction `1 - (j : ℝ)` is in the reals,
so in particular `j = 0` gives the growing factor and `j = 2` the decaying factor.
At `k = j = 0`, the zeroth derivative is the value of the map. `ContDiffOn` is
Banach-valued smoothness on an open set, hence also gives operator-norm continuity
of every iterated derivative, not merely smoothness after pointwise evaluation.
`HasFDerivAt` states both existence and vanishing of the path derivative at zero.

Proof to be formalized in stage 3:

1. Apply `G09A2B1A_SmoothRescaledRemainder` to the jointly smooth remainder `R`.
   The explicit integral
   `H(p,w,theta) = integral_0^1 D_w R(p,s*theta*w)[w] ds`
   is smooth on `V × E × ℝ` and satisfies `theta • H = R(p,theta • w)` by the
   fundamental theorem of calculus and `R(p,0)=0`. At `theta=0` its value is
   `D_w R(p,0)[w]=0`. This removes the apparent rescaling singularity exactly.

2. For nonnegative time put `theta(t)=exp(-beta*t)`. Nonnegativity of `beta`
   implies `0 < theta(t) ≤ 1`. This continuous function takes values in the
   compact interval `[0,1]`, including when `beta=0`, when it is constant one.
   No smoothness with respect to `beta` or compactness of the time domain is used.

3. Apply `G09A2B1B_CompactCoefficientSuperposition` to `H` and this coefficient.
   It constructs a bounded continuous output `S(p,y)(t)=H(p,y(t),theta(t))` and
   proves joint smoothness in the Banach sup norm. Local uniform estimates use
   compact finite-dimensional parameter/state/coefficient rectangles, with a
   state-value bound from `‖y‖`. They do not use compactness of a path-space ball.
   Extend the family by zero outside `V`; openness makes this irrelevant locally.

4. At finite time `theta(t)>0`, the integral identity gives precisely
   `S(p,y)(t)=exp(beta*t) • R(p,exp(-beta*t) • y(t))`. It gives `S(p,0)=0`.
   Apply the global `ell`-Lipschitz inequality pointwise. The positive factors
   `theta(t)` and its inverse cancel, leaving `ell*‖y(t)-z(t)‖≤ell*‖y-z‖`.
   The bounded-continuous-function norm characterization yields the asserted
   path norm inequality. Pointwise extensionality gives uniqueness on `V`.

5. Smoothness is already established before identifying the derivatives.
   Continuous-linear evaluation at a fixed `t`, and the derivative formula of
   the compact-coefficient child, identify the evaluated joint derivative with
   that of `(p,w) ↦ theta(t)⁻¹ • R(p,theta(t) • w)`. The linear chain rule in
   each of the appended slots gives one factor `theta(t)` per state direction
   and none per parameter direction. Multilinearity and exponential identities
   yield the factor `exp((1-j)*beta*t)` in the conclusion, for every `k,j`.
   Order zero is the value identity. Boundedness and operator-norm continuity
   come from the Banach-valued derivatives, not from pointwise differentiation.

6. Specialize to `k=0,j=1,y=0`: the factor is one and `D_w R(p,0)=0`.
   Extensionality in time and in the path direction gives the zero continuous
   linear derivative. Joint smoothness supplies differentiability of the path
   slice, yielding `HasFDerivAt`. All steps allow `beta=0`, `ell=0`, empty `V`
   and zero-dimensional `Q`. The original global derivative bounds are retained;
   the compact-coefficient argument only needs local bounds implied by smoothness.
-/
theorem weightedSuperposition
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (V : Set Q) (hV : IsOpen V)
    (R : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hR : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (V ×ˢ univ))
    (hRzero : ∀ p ∈ V, R p 0 = 0)
    (hRderiv : ∀ p ∈ V, fderiv ℝ (R p) 0 = 0)
    (ell : ℝ) (hell : 0 ≤ ell)
    (hRlip : ∀ p ∈ V, LipschitzWith ⟨ell, hell⟩ (R p))
    (_hRbounds : ∀ K : Set Q, IsCompact K → K ⊆ V → ∀ n : ℕ,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ w : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2) (p, w)‖ ≤ M)
    (beta : ℝ) (hbeta : 0 ≤ beta) :
    let I := Ici (0 : ℝ)
    let B := BoundedContinuousFunction I (ℝ × ℝ)
    ∃ S : Q → B → B,
      (∀ p ∈ V, ∀ y : B, ∀ t : I,
        S p y t = Real.exp (beta * (t : ℝ)) •
          R p (Real.exp (-beta * (t : ℝ)) • y t)) ∧
      ContDiffOn ℝ ∞ (fun z : Q × B ↦ S z.1 z.2) (V ×ˢ univ) ∧
      (∀ p ∈ V, S p 0 = 0) ∧
      (∀ p ∈ V, ∀ y z : B, ‖S p y - S p z‖ ≤ ell * ‖y - z‖) ∧
      (∀ p ∈ V, HasFDerivAt (S p) (0 : B →L[ℝ] B) (0 : B)) ∧
      (∀ k j : ℕ, ∀ p ∈ V, ∀ y : B, ∀ h : Fin k → Q, ∀ v : Fin j → B, ∀ t : I,
        (iteratedFDeriv ℝ (k + j) (fun z : Q × B ↦ S z.1 z.2) (p, y)
          (Fin.append (fun i ↦ (h i, (0 : B))) (fun i ↦ ((0 : Q), v i)))) t =
        Real.exp ((1 - (j : ℝ)) * beta * (t : ℝ)) •
          iteratedFDeriv ℝ (k + j) (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2)
            (p, Real.exp (-beta * (t : ℝ)) • y t)
            (Fin.append (fun i ↦ (h i, (0 : ℝ × ℝ))) (fun i ↦ ((0 : Q), v i t)))) ∧
      (∀ T : Q → B → B,
        (∀ p ∈ V, ∀ y : B, ∀ t : I,
          T p y t = Real.exp (beta * (t : ℝ)) •
            R p (Real.exp (-beta * (t : ℝ)) • y t)) →
        ∀ p ∈ V, ∀ y : B, T p y = S p y) := by
  let I := Ici (0 : ℝ)
  let B := BoundedContinuousFunction I (ℝ × ℝ)
  let H : Q → (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun p w theta ↦
    ∫ s in (0 : ℝ)..1, (fderiv ℝ (R p) ((s * theta) • w)) w
  obtain ⟨_, hH, _, _, hH0, hHscale, _⟩ := smoothRescaledRemainder V hV R hR hRzero
  let theta : I → ℝ := fun t ↦ Real.exp (-beta * (t : ℝ))
  have htheta : Continuous theta := Real.continuous_exp.comp
    (continuous_const.mul continuous_subtypeVal)
  have htheta_range : ∀ t : I, 0 ≤ theta t ∧ theta t ≤ 1 := by
    intro t
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbeta) t.property
  obtain ⟨S, hS, hSm, _, hSd, _⟩ :=
    compactCoefficientSuperposition V hV theta htheta htheta_range H hH
  have hformula : ∀ p ∈ V, ∀ y : B, ∀ t : I,
      S p y t = Real.exp (beta * (t : ℝ)) • R p (theta t • y t) := by
    intro p hp y t
    rw [hS p hp y t]
    change H p (y t) (theta t) = _
    rw [show H p (y t) (theta t) = (theta t)⁻¹ • R p (theta t • y t) from
      hHscale p hp (y t) (theta t) (Real.exp_ne_zero _)]
    congr 1
    simp [theta, ← Real.exp_neg, neg_mul]
  have hzero : ∀ p ∈ V, S p 0 = 0 := by
    intro p hp
    apply BoundedContinuousFunction.ext
    intro t
    simpa using (hS p hp 0 t).trans (hH0 p hp (theta t))
  have hlip : ∀ p ∈ V, ∀ y z : B, ‖S p y - S p z‖ ≤ ell * ‖y - z‖ := by
    intro p hp y z
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hell (norm_nonneg _))).mpr
    intro t
    change ‖S p y t - S p z t‖ ≤ _
    rw [hformula p hp y t, hformula p hp z t, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (beta * (t : ℝ)) * (ell * ‖theta t • y t - theta t • z t‖) :=
        mul_le_mul_of_nonneg_left ((hRlip p hp).norm_sub_le _ _) (Real.exp_pos _).le
      _ = ell * ‖y t - z t‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (beta * (t : ℝ)) * theta t = 1 := by
          change Real.exp (beta * (t : ℝ)) * Real.exp (-beta * (t : ℝ)) = 1
          rw [← Real.exp_add]
          simp [neg_mul]
        calc
          _ = (Real.exp (beta * (t : ℝ)) * theta t) * (ell * ‖y t - z t‖) := by ring
          _ = _ := by rw [he, one_mul]
      _ ≤ ell * ‖y - z‖ := mul_le_mul_of_nonneg_left
        ((y - z).norm_coe_le_norm t) hell
  have hderiv : ∀ p ∈ V, HasFDerivAt (S p) (0 : B →L[ℝ] B) (0 : B) := by
    intro p hp
    have hsmooth : ContDiff ℝ ∞ (S p) := by
      apply contDiffOn_univ.mp
      exact hSm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨hp, mem_univ _⟩)
    have hrsmooth : ContDiff ℝ ∞ (R p) := by
      apply contDiffOn_univ.mp
      exact hR.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨hp, mem_univ _⟩)
    have hd := (hsmooth.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (0 : B))
    have hrd : HasFDerivAt (R p) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
      simpa [hRderiv p hp] using
        (hrsmooth.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (0 : ℝ × ℝ))
    have heq : fderiv ℝ (S p) 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      apply BoundedContinuousFunction.ext
      intro t
      let ev : B →L[ℝ] (ℝ × ℝ) := BoundedContinuousFunction.evalCLM ℝ t
      have hpoint : HasFDerivAt (fun y : B ↦ S p y t) (0 : B →L[ℝ] (ℝ × ℝ)) 0 := by
        have hrd' : HasFDerivAt (R p) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
            ((theta t • ev) 0) := by simpa using hrd
        have hh := (hrd'.comp (0 : B) (theta t • ev).hasFDerivAt).const_smul
          (Real.exp (beta * (t : ℝ)))
        simpa only [ContinuousLinearMap.map_zero, ContinuousLinearMap.zero_comp,
          smul_zero, smul_apply, ev, BoundedContinuousFunction.evalCLM]
          using hh.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y ↦ hformula p hp y t))
      have hu := ((ev.hasFDerivAt).comp (0 : B) hd).unique hpoint
      exact congrArg (fun L : B →L[ℝ] (ℝ × ℝ) ↦ L v) hu
    simpa [heq] using hd
  refine ⟨S, hformula, hSm, hzero, hlip, hderiv, ?_, ?_⟩
  · intro k j p hp y h v t
    let U : Set (Q × (ℝ × ℝ)) := V ×ˢ univ
    have hU : IsOpen U := hV.prod isOpen_univ
    let A : (Q × (ℝ × ℝ)) →L[ℝ] (Q × (ℝ × ℝ)) :=
      (ContinuousLinearMap.id ℝ Q).prodMap (theta t • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    have hpre : A ⁻¹' U = U := by ext z; simp [A, U]
    have hA : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ R (A z).1 (A z).2) U :=
      hR.comp A.contDiff.contDiffOn (fun z hz ↦ hz)
    have hEq : (fun z : Q × (ℝ × ℝ) ↦ H z.1 z.2 (theta t)) =ᶠ[nhds (p, y t)]
        (fun z ↦ (theta t)⁻¹ • R (A z).1 (A z).2) := by
      filter_upwards [hU.mem_nhds (show (p, y t) ∈ U from ⟨hp, mem_univ _⟩)] with z hz
      exact hHscale z.1 hz.1 z.2 (theta t) (Real.exp_ne_zero _)
    have hchain : iteratedFDeriv ℝ (k + j)
        (fun z : Q × (ℝ × ℝ) ↦ R (A z).1 (A z).2) (p, y t) =
        (iteratedFDeriv ℝ (k + j) (fun z : Q × (ℝ × ℝ) ↦ R z.1 z.2)
          (p, theta t • y t)).compContinuousLinearMap (fun _ ↦ A) := by
      have hh := A.iteratedFDerivWithin_comp_right hR hU.uniqueDiffOn
        ((hU.preimage A.continuous).uniqueDiffOn)
        (show A (p, y t) ∈ U from ⟨hp, mem_univ _⟩)
        (i := k + j) (by simp)
      rw [hpre] at hh
      rw [iteratedFDerivWithin_of_isOpen _ hU ⟨hp, mem_univ _⟩,
        iteratedFDerivWithin_of_isOpen _ hU ⟨hp, mem_univ _⟩] at hh
      exact hh
    let a : Fin (k + j) → Q × (ℝ × ℝ) :=
      Fin.append (fun i ↦ (h i, (0 : ℝ × ℝ))) (fun i ↦ ((0 : Q), v i t))
    let c : Fin (k + j) → ℝ := Fin.append (fun _ ↦ 1) (fun _ ↦ theta t)
    have hslots : (fun i ↦ A ((Fin.append (fun i ↦ (h i, (0 : B)))
        (fun i ↦ ((0 : Q), v i)) i).1,
        ((Fin.append (fun i ↦ (h i, (0 : B)))
        (fun i ↦ ((0 : Q), v i)) i).2 t))) = (fun i ↦ c i • a i) := by
      funext i
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp [A, a, c]
    have hprod : (∏ i, c i) = theta t ^ j := by
      rw [Fin.prod_univ_add]
      simp [c]
    rw [hSd (k + j) p hp y _ t, (hEq.iteratedFDeriv ℝ (k + j)).self_of_nhds,
      iteratedFDeriv_const_smul_apply' ((hA.contDiffAt
        (hU.mem_nhds ⟨hp, mem_univ _⟩)).of_le (by simp)), hchain]
    simp only [smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [hslots, ContinuousMultilinearMap.map_smul_univ, hprod, smul_smul]
    change ((theta t)⁻¹ * theta t ^ j) • _ = _
    have hexp : (theta t)⁻¹ * theta t ^ j =
        Real.exp ((1 - (j : ℝ)) * beta * (t : ℝ)) := by
      dsimp [theta]
      rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
  · intro T hT p hp y
    apply BoundedContinuousFunction.ext
    intro t
    exact (hT p hp y t).trans (hformula p hp y t).symm

end Hilbert16
