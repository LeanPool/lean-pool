/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Affine coordinates of integral curves in regular tubes

Source: the regular-tube argument underlying §2.4, lines 269–280 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, expanded in
`coord/PROOF_ROUTE.md`, Section 2 item 5. DAG: `G11B_TubeCoordinateEvolution`.
-/

@[expose] public section

open Set
open scoped Topology

namespace OpenPartialHomeomorph

/-- In a parameter-preserving regular tube, inverse time increases by elapsed physical
time and the transverse coordinate is constant along every contained integral curve.

Source: §2.4, lines 269–280, the regular-tube step of the first-return construction.

Proof: At a target point, fix the parameter and transverse coordinate of its inverse.
The corresponding time slice solves the given ODE. Composing it with the differentiable
inverse chart gives the identity time slice. Uniqueness of derivatives therefore sends
the augmented field `(0,X)` to `(0,(1,0))` under the inverse differential. Apply the chain
rule to any contained integral curve, including its within-derivatives at endpoints.
Subtract `(t,0)` from its inverse spatial coordinates. The resulting derivative is zero;
the mean-value bound on the convex time set makes this difference constant. No bounded
flight time, field completeness, injectivity of the supplied orbit, or prior first-return
property is needed. Empty and singleton time sets are allowed.
-/
theorem tubeCoordinates_integralCurve
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × E))
    (V : Set Q) (I J : Set ℝ) (hI : IsOpen I)
    (hsource : e.source = V ×ˢ (I ×ˢ J))
    (hparam : ∀ z ∈ e.source, (e z).1 = z.1)
    (hinverse : DifferentiableOn ℝ e.symm e.target)
    (X : Q → E → E)
    (hode : ∀ p ∈ V, ∀ t ∈ I, ∀ r ∈ J,
      HasDerivAt (fun a ↦ (e (p, (a, r))).2) (X p (e (p, (t, r))).2) t)
    (p : Q) (S : Set ℝ) (hS : Convex ℝ S) (path : ℝ → E)
    (hpath : IsIntegralCurveOn path (fun _ ↦ X p) S)
    (hcontained : ∀ t ∈ S, (p, path t) ∈ e.target) :
    ∀ a ∈ S, ∀ b ∈ S,
      (e.symm (p, path b)).2 =
        ((e.symm (p, path a)).2.1 + (b - a), (e.symm (p, path a)).2.2) := by
  have hcoords : ∀ t ∈ S,
      HasDerivWithinAt (fun t ↦ (e.symm (p, path t)).2) (1, 0) S t := by
    intro t ht
    let z := e.symm (p, path t)
    have hz : z ∈ e.source := e.map_target (hcontained t ht)
    have hzprod : z ∈ V ×ˢ (I ×ˢ J) := hsource ▸ hz
    have hez : e z = (p, path t) := e.right_inv (hcontained t ht)
    have hzp : z.1 = p := (hparam z hz).symm.trans (congrArg Prod.fst hez)
    have hpt : (p, (z.2.1, z.2.2)) = z := by simp [← hzp]
    have hvalue : (p, (e (p, (z.2.1, z.2.2))).2) = (p, path t) := by
      rw [hpt, hez]
    have hd := (hinverse.differentiableAt
      (e.open_target.mem_nhds (hcontained t ht))).hasFDerivAt
    have hslice := (hasDerivAt_const z.2.1 p).prodMk
      (hode p (hzp ▸ hzprod.1) z.2.1 hzprod.2.1 z.2.2 hzprod.2.2)
    have hcomp := hd.comp_hasDerivAt_of_eq z.2.1 hslice hvalue.symm
    have hidentity : HasDerivAt (fun a : ℝ ↦ (p, (a, z.2.2)))
        (fderiv ℝ e.symm (p, path t) (0, X p (path t))) z.2.1 := by
      have hcomp' : HasDerivAt
          (fun a ↦ e.symm (p, (e (p, (a, z.2.2))).2))
          (fderiv ℝ e.symm (p, path t) (0, X p (path t))) z.2.1 := by
        simpa only [hpt, hez, Function.comp_def] using hcomp
      apply hcomp'.congr_of_eventuallyEq
      filter_upwards [hI.mem_nhds hzprod.2.1] with a ha
      have hmem : (p, (a, z.2.2)) ∈ e.source := by
        rw [hsource]
        exact ⟨hzp ▸ hzprod.1, ha, hzprod.2.2⟩
      have hp := hparam (p, (a, z.2.2)) hmem
      have heq : (p, (e (p, (a, z.2.2))).2) = e (p, (a, z.2.2)) := by
        exact Prod.ext hp.symm rfl
      rw [heq, e.left_inv hmem]
    have hlinear := hidentity.unique ((hasDerivAt_const z.2.1 p).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2)))
    have hactual := hd.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t S p).prodMk (hpath t ht))
    rw [hlinear] at hactual
    exact hactual.snd
  let f : ℝ → ℝ × ℝ := fun t ↦ (e.symm (p, path t)).2 - (t, 0)
  have hf : ∀ t ∈ S, HasDerivWithinAt f 0 S t := by
    intro t ht
    simpa only [f, Pi.sub_apply, id_eq, sub_self] using! (hcoords t ht).sub
      (((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt)
  intro a ha b hb
  have hbound := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ ↦ (norm_zero.le : ‖(0 : ℝ × ℝ)‖ ≤ (0 : ℝ))) ha hb
  have heq : f b = f a := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
  have ht := congrArg Prod.fst heq
  have hr := congrArg Prod.snd heq
  apply Prod.ext
  · change (e.symm (p, path b)).2.1 - b = (e.symm (p, path a)).2.1 - a at ht
    dsimp only
    linarith
  · simpa only [f, Prod.snd_sub, sub_zero] using hr

end OpenPartialHomeomorph
