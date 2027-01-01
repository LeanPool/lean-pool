/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaChain

/-! # Rules for square roots of local densities -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g : X → ℝ}

/-- The square root of the local energy density. -/
def localSlope (f : X → ℝ) (x : X) := Real.sqrt (h.localGamma d f x)

theorem localSlope_sq (f : X → ℝ) (x : X) :
    (h.localSlope d f x)^2 = h.localGamma d f x :=
  Real.sq_sqrt (h.localGamma_nonneg d f x)

theorem localSlope_linear (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g) (a b : ℝ) :
    ∀ᵐ x ∂μ, h.localSlope d (fun y => a*f y + b*g y) x ≤
      |a| * h.localSlope d f x + |b| * h.localSlope d g x := by
  obtain ⟨p,q⟩ := h.localGamma_smul d hf a
  obtain ⟨r,s⟩ := h.localGamma_smul d hg b
  have t := h.localGamma_add d p r
  simp only [Measure.restrict_univ] at t q s
  filter_upwards [t,q,s] with x hx he hi
  rw [he,hi,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs] at hx
  exact hx

theorem localSlope_centerSq (hf : D.LocalDomain univ f) (cf : Continuous f) (a : ℝ) :
    D.LocalDomain univ (fun y => (f y - a)^2) ∧
    ∀ᵐ x ∂μ, h.localSlope d (fun y => (f y - a)^2) x ≤
      |2 * (f x - a)| * h.localSlope d f x := by
  have e (x : ℝ) : HasDerivAt (fun z => (z-a)^2) (2 * (x-a)) x := by
    simpa [Pi.pow_def] using (((hasDerivAt_id' x).sub_const a).pow 2)
  obtain ⟨p,q⟩ := h.localGamma_chain d isOpen_univ (fun _ => mem_univ _)
    (fun z _ => e z) (by fun_prop) cf hf
  refine ⟨p,?_⟩
  filter_upwards [q] with x hx
  have s := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at s
  exact s

theorem localSlope_prod_shift (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (cf : Continuous f) (cg : Continuous g) (a b : ℝ) :
    ∀ᵐ x ∂μ, h.localSlope d (fun y => f y*g y) x ≤
      (|(1/4:ℝ)| * (|2*((f x + g x) - (a+b))| * h.localSlope d (fun y => f y + g y) x) +
        |-(1/4:ℝ)| * (|2*((f x - g x) - (a-b))| * h.localSlope d (fun y => f y - g y) x)) +
      (|b| * h.localSlope d f x + |a| * h.localSlope d g x) := by
  have u : D.LocalDomain univ (fun x => f x + g x) := by simpa using hf.linear hg 1 1
  have v : D.LocalDomain univ (fun x => f x - g x) := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using hf.linear hg 1 (-1)
  obtain ⟨p,P⟩ := h.localSlope_centerSq d u (cf.add cg) (a+b)
  obtain ⟨q,Q⟩ := h.localSlope_centerSq d v (cf.sub cg) (a-b)
  have r := h.localSlope_linear d p q (1/4) (-(1/4))
  have s := h.localSlope_linear d hf hg b a
  have t := h.localSlope_linear d (p.linear q (1/4) (-(1/4))) (hf.linear hg b a) 1 1
  simp only [one_mul,abs_one] at t
  let A (x) := (1/4:ℝ) * ((f x+g x)-(a+b))^2 + -(1/4:ℝ) * ((f x-g x)-(a-b))^2
  have j : (fun y => f y*g y) = fun y => (A y + (b*f y + a*g y)) + -(a*b) := by
    ext y
    unfold A
    ring
  have k : h.localSlope d (fun y => f y*g y) =
      h.localSlope d (fun y => A y + (b*f y + a*g y)) := by
    unfold localSlope
    rw [j,h.localGamma_add_const]
  rw [k]
  filter_upwards [P,Q,r,s,t] with x h1 h2 h3 h4 h5
  exact h5.trans (add_le_add (h3.trans (add_le_add
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))) h4)

end
end LiYau.FormData.IsDirichlet
