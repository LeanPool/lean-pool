/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Nonvanishing of transverse tube derivatives
Source: the regular coordinate argument of manuscript §2.4, lines 269–280.
-/

@[expose] public section

open Set
open scoped Topology
namespace OpenPartialHomeomorph

/-- A curve transverse to the field has nonzero derivative of its transverse tube
coordinate. Source: §2.4, regular passage orientation.
The inverse differential sends the field to the unit time vector. It is injective
by the differentiated right inverse identity. The parameter component of the
curve's inverse derivative is zero. If its transverse component were also zero,
that derivative would be a multiple of the time vector; injectivity would make
the curve tangent a multiple of the field, contradicting transversality.
DAG: G11_TubeTransverseRegularity. -/
theorem tubeTransverse_deriv_ne_zero
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × E))
    (V : Set Q) (I J : Set ℝ) (hI : IsOpen I)
    (hsource : e.source = V ×ˢ (I ×ˢ J))
    (hparam : ∀ z ∈ e.source, (e z).1 = z.1)
    (hback : ∀ z ∈ e.target, (e.symm z).1 = z.1)
    (hforward : DifferentiableOn ℝ e e.source)
    (hinverse : DifferentiableOn ℝ e.symm e.target)
    (X : Q → E → E)
    (hode : ∀ p ∈ V, ∀ t ∈ I, ∀ r ∈ J,
      HasDerivAt (fun a ↦ (e (p, (a, r))).2) (X p (e (p, (t, r))).2) t)
    (p : Q) (path : ℝ → E) (a : ℝ)
    (hpath : DifferentiableAt ℝ path a)
    (htransverse : ∀ c : ℝ, deriv path a ≠ c • X p (path a))
    (hcontained : (p, path a) ∈ e.target) :
    deriv (fun t ↦ (e.symm (p, path t)).2.2) a ≠ 0 := by
  let z := e.symm (p, path a)
  have hz : z ∈ e.source := e.map_target (hcontained)
  have hzprod : z ∈ V ×ˢ (I ×ˢ J) := hsource ▸ hz
  have hez : e z = (p, path a) := e.right_inv (hcontained)
  have hzp : z.1 = p := (hparam z hz).symm.trans (congrArg Prod.fst hez)
  have hpt : (p, (z.2.1, z.2.2)) = z := by simp [← hzp]
  have hvalue : (p, (e (p, (z.2.1, z.2.2))).2) = (p, path a) := by
    rw [hpt, hez]
  have hd := (hinverse.differentiableAt
    (e.open_target.mem_nhds (hcontained))).hasFDerivAt
  have hslice := (hasDerivAt_const z.2.1 p).prodMk
    (hode p (hzp ▸ hzprod.1) z.2.1 hzprod.2.1 z.2.2 hzprod.2.2)
  have hcomp := hd.comp_hasDerivAt_of_eq z.2.1 hslice hvalue.symm
  have hidentity : HasDerivAt (fun a : ℝ ↦ (p, (a, z.2.2)))
      (fderiv ℝ e.symm (p, path a) (0, X p (path a))) z.2.1 := by
    have hcomp' : HasDerivAt
        (fun a ↦ e.symm (p, (e (p, (a, z.2.2))).2))
        (fderiv ℝ e.symm (p, path a) (0, X p (path a))) z.2.1 := by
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
  have hactual : HasDerivAt (fun t ↦ e.symm (p, path t))
      (fderiv ℝ e.symm (p, path a) (0, deriv path a)) a :=
    hd.comp_hasDerivAt a ((hasDerivAt_const a p).prodMk hpath.hasDerivAt)
  let L := fderiv ℝ e.symm (p, path a)
  have hleft : Function.Injective L := by
    have hf := (hforward.differentiableAt (e.open_source.mem_nhds hz)).hasFDerivAt
    have hright : (fun w ↦ e (e.symm w)) =ᶠ[nhds (p, path a)] id :=
      e.eventually_right_inverse hcontained
    have hid := (hf.comp (p, path a) hd).congr_of_eventuallyEq hright.symm
    have heq := hid.unique (hasFDerivAt_id (𝕜 := ℝ) (p, path a))
    apply Function.LeftInverse.injective (f := L) (g := fderiv ℝ e z)
    intro w
    exact congrArg (fun M : (Q × E) →L[ℝ] (Q × E) ↦ M w) heq
  have hpar : (L (0, deriv path a)).1 = 0 := by
    have hc : HasDerivAt (fun t ↦ (e.symm (p, path t)).1)
        (L (0, deriv path a)).1 a := hactual.fst
    have heq : (fun t ↦ (e.symm (p, path t)).1) =ᶠ[nhds a] fun _ ↦ p := by
      filter_upwards [(continuousAt_const.prodMk hpath.continuousAt)
        (e.open_target.mem_nhds hcontained)] with t ht
      exact hback _ ht
    exact (hc.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const a p)
  intro hzero
  have hr : (L (0, deriv path a)).2.2 = 0 := by
    have hrr : HasDerivAt (fun t ↦ (e.symm (p, path t)).2.2)
        (L (0, deriv path a)).2.2 a := hactual.snd.snd
    rw [← hrr.deriv]
    exact hzero
  have heq : L (0, deriv path a) = (L (0, deriv path a)).2.1 • L (0, X p (path a)) := by
    change L (0, deriv path a) = _ • fderiv ℝ e.symm (p, path a) _
    rw [hlinear]
    apply Prod.ext
    · simpa using hpar
    · apply Prod.ext
      · simp
      · simpa using hr
  have heq' := hleft (heq.trans (map_smul L _ _).symm)
  exact htransverse (L (0, deriv path a)).2.1 (congrArg Prod.snd heq')

end OpenPartialHomeomorph
