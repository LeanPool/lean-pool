/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Transverse tube coordinates along a spatial tangent arc
Source: the regular transport argument of manuscript §2.4, lines 269–280.
-/

@[expose] public section

open Set
open scoped Topology
namespace OpenPartialHomeomorph

/-- A spatial arc tangent to the tube field has constant transverse coordinate.
Source: §2.4, lines 269–280. The inverse differential sends the augmented field
vector to the unit time vector, by differentiating a tube time slice and its inverse.
Thus the field is nonzero. If the field is a scalar multiple of the arc derivative,
that scalar is nonzero, and the transverse derivative of the arc is zero. The
mean-value estimate on the convex parameter set makes this coordinate constant.
No orientation or positivity of the scalar tangent coefficient is required.
DAG: G11B_TubeTransverseTangency. -/
theorem tubeTransverse_tangentArc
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
    (hpath : ∀ t ∈ S, DifferentiableAt ℝ path t)
    (htangent : ∀ t ∈ S, ∃ a : ℝ, X p (path t) = a • deriv path t)
    (hcontained : ∀ t ∈ S, (p, path t) ∈ e.target) :
    ∀ a ∈ S, ∀ b ∈ S, (e.symm (p, path b)).2.2 = (e.symm (p, path a)).2.2 := by
  have hcoords : ∀ t ∈ S,
      HasDerivWithinAt (fun t ↦ (e.symm (p, path t)).2.2) 0 S t := by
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
      have heq : (p, (e (p, (a, z.2.2))).2) = e (p, (a, z.2.2)) :=
        Prod.ext hp.symm rfl
      rw [heq, e.left_inv hmem]
    have hlinear := hidentity.unique ((hasDerivAt_const z.2.1 p).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2)))
    obtain ⟨a, ha⟩ := htangent t ht
    have hscaled : ((0 : Q), X p (path t)) = a • ((0 : Q), deriv path t) := by
      simp [ha]
    rw [hscaled, map_smul] at hlinear
    have ha0 : a ≠ 0 := by
      intro heq
      have hh := congrArg (fun w : Q × (ℝ × ℝ) ↦ w.2.1) hlinear
      simp [heq] at hh
    have hr : (fderiv ℝ e.symm (p, path t) (0, deriv path t)).2.2 = 0 := by
      have hh := congrArg (fun w : Q × (ℝ × ℝ) ↦ w.2.2) hlinear
      change a * _ = 0 at hh
      exact (mul_eq_zero.mp hh).resolve_left ha0
    have hactual := hd.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hpath t ht).hasDerivAt)
    have hactual' : HasDerivAt (fun t ↦ (e.symm (p, path t)).2.2)
        (fderiv ℝ e.symm (p, path t) (0, deriv path t)).2.2 t := hactual.snd.snd
    rw [hr] at hactual'
    exact hactual'.hasDerivWithinAt
  intro a ha b hb
  have hbound := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hcoords
    (fun _ _ ↦ (norm_zero.le : ‖(0 : ℝ)‖ ≤ (0 : ℝ))) ha hb
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound

end OpenPartialHomeomorph
