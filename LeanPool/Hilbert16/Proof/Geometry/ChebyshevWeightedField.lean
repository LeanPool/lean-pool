/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcSpeed
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit

/-! # Dynamics of arbitrary positive weights on the source boundary

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213.
DAG node: `G03_ChebyshevWeightedField`. This module has no dependency on InvariantSaddles.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16
open Hilbert16Target ChebyshevGeometry

/-- Positive weights give the source boundary direction and a complete orbit on every
enumerated geometric edge. No interpolation or saddle-ratio hypothesis is needed.

Source: §2.2, lines 205–213. Polynomial differentiation identifies the rotated formal
gradient with the geometric tangent. At a corner two factors vanish, so the field is
zero. On an open edge only its active summand survives, with strictly positive scalar
coefficient. The bottom factor has negative vertical derivative; the upper factors have
positive vertical derivative, by `heightControl`. This proves the stated x-direction.
The geometric edge tangent is another positive multiple of the same rotated gradient.
`regularArcSpeed` constructs a C1 scalar speed vanishing at the endpoints, and
`regularArcOrbit` supplies the complete trajectory with its exact image and limits. -/
theorem chebyshevWeightedField (s : ℕ) (hs : 2 ≤ s) (g : Geometry s)
    (F w : Fin 3 → MvPolynomial (Fin 2) ℝ)
    (heval : ∀ (i : Fin 3) (p : ℝ × ℝ),
      MvPolynomial.eval ![p.1, p.2] (F i) = factor s i p)
    (hw : ∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (w i)) :
    let X : PolynomialVectorField := fun i ↦
      w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] i +
      w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] i +
      w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] i
    let V := fun p : ℝ × ℝ ↦ (fieldValue X ![p.1, p.2] 0, fieldValue X ![p.1, p.2] 1)
    (∀ p ∈ ChebyshevData.boundary s \ range g.vertex,
      (p.2 = ChebyshevData.bottomLevel ∧ 0 < (V p).1) ∨
      (ChebyshevData.bottomLevel < p.2 ∧ (V p).1 < 0)) ∧
    (∀ e, ∃ γ : ℝ → ℝ × ℝ,
      Function.Injective γ ∧ range γ = g.edge e '' Ioo 0 1 ∧
      (∀ t, HasDerivAt γ (V (γ t)) t) ∧
      Tendsto γ atBot (𝓝 (g.vertex e)) ∧
      Tendsto γ atTop (𝓝 (g.vertex (next e)))) := by
  dsimp only
  let X : PolynomialVectorField := fun i ↦
    w 0 * F 1 * F 2 * ![-MvPolynomial.pderiv 1 (F 0), MvPolynomial.pderiv 0 (F 0)] i +
    w 1 * F 0 * F 2 * ![-MvPolynomial.pderiv 1 (F 1), MvPolynomial.pderiv 0 (F 1)] i +
    w 2 * F 0 * F 1 * ![-MvPolynomial.pderiv 1 (F 2), MvPolynomial.pderiv 0 (F 2)] i
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have heqE (p : ℝ × ℝ) : E.symm p = ![p.1, p.2] := rfl
  let V : (ℝ × ℝ) → ℝ × ℝ := fun p ↦ E (fieldValue X (E.symm p))
  have hF (i : Fin 3) : (fun p : ℝ × ℝ ↦ MvPolynomial.eval (E.symm p) (F i)) =
      factor s i := funext (heval i)
  have hdiff (i : Fin 3) : Differentiable ℝ (factor s i) := by
    rw [← hF i]
    intro p
    exact ((AnalyticOnNhd.eval_mvPolynomial (F i)) _ (mem_univ _)).differentiableAt.comp
      p E.symm.differentiableAt
  have hrot (i : Fin 3) (p : ℝ × ℝ) :
      (-MvPolynomial.eval (E.symm p) (MvPolynomial.pderiv 1 (F i)),
        MvPolynomial.eval (E.symm p) (MvPolynomial.pderiv 0 (F i))) =
      ChebyshevData.J (ChebyshevGeometry.gradient s i p) := by
    have hj := (polynomialJacobian (fun _ ↦ F i)).2.1 (E.symm p)
    have hd := (hasFDerivAt_pi.mp hj.1 0).comp p E.symm.hasFDerivAt
    change HasFDerivAt
      (fun x ↦ MvPolynomial.eval (E.symm x) (F i)) _ p at hd
    rw [hF i] at hd
    rw [ChebyshevGeometry.gradient, hd.fderiv]
    simp [ChebyshevData.J, ContinuousLinearMap.comp_apply, Fin.sum_univ_two, E]
  have hzero (k : Fin (size s)) : V (g.vertex k) = 0 := by
    have hk := g.vertex_range ▸ (mem_range_self k : g.vertex k ∈ range g.vertex)
    have hz : (MvPolynomial.eval (E.symm (g.vertex k)) (F 0) = 0 ∧
        MvPolynomial.eval (E.symm (g.vertex k)) (F 1) = 0) ∨
        (MvPolynomial.eval (E.symm (g.vertex k)) (F 1) = 0 ∧
        MvPolynomial.eval (E.symm (g.vertex k)) (F 2) = 0) := by
      change (MvPolynomial.eval ![(g.vertex k).1, (g.vertex k).2] (F 0) = 0 ∧
        MvPolynomial.eval ![(g.vertex k).1, (g.vertex k).2] (F 1) = 0) ∨
        (MvPolynomial.eval ![(g.vertex k).1, (g.vertex k).2] (F 1) = 0 ∧
        MvPolynomial.eval ![(g.vertex k).1, (g.vertex k).2] (F 2) = 0)
      simpa [heval, factor] using hk
    rcases hz with h | h <;> simp only [heqE] at h <;> ext <;>
      simp [V, X, fieldValue, E, h.1, h.2]
  have htan (e : Fin (size s)) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∃ a : ℝ, 0 < a ∧ V (g.edge e r) = a • ChebyshevData.J
        (ChebyshevGeometry.gradient s (g.active e) (g.edge e r)) := by
    let p := g.edge e r
    let z := E.symm p
    have h0 : MvPolynomial.eval z (F (g.active e)) = 0 :=
      (heval _ p).trans (g.edge_factor_zero e r ⟨hr.1.le, hr.2.le⟩)
    have hn (i : Fin 3) (hi : i ≠ g.active e) : MvPolynomial.eval z (F i) < 0 := by
      change MvPolynomial.eval ![p.1, p.2] (F i) < 0
      rw [heval i p]
      exact g.edge_other_negative e r hr i hi
    generalize hi : g.active e = i at h0 hn ⊢
    fin_cases i <;> simp only [z, p, heqE] at h0
    · change MvPolynomial.eval ![(g.edge e r).1, (g.edge e r).2] (F 0) = 0 at h0
      refine ⟨MvPolynomial.eval z (w 0) * MvPolynomial.eval z (F 1) *
        MvPolynomial.eval z (F 2), ?_, ?_⟩
      · have := mul_pos (hw 0 z) (mul_pos_of_neg_of_neg (hn 1 (by decide)) (hn 2 (by decide)))
        simpa only [mul_assoc] using this
      · rw [← hrot]
        ext <;> simp [V, X, fieldValue, E, h0, z, p, mul_assoc]
    · change MvPolynomial.eval ![(g.edge e r).1, (g.edge e r).2] (F 1) = 0 at h0
      exact ⟨MvPolynomial.eval z (w 1) * MvPolynomial.eval z (F 0) *
        MvPolynomial.eval z (F 2), by
          have := mul_pos (hw 1 z) (mul_pos_of_neg_of_neg (hn 0 (by decide)) (hn 2 (by decide)))
          simpa only [mul_assoc] using this, by
          rw [← hrot]
          ext <;> simp [V, X, fieldValue, E, h0, z, p, mul_assoc]⟩
    · change MvPolynomial.eval ![(g.edge e r).1, (g.edge e r).2] (F 2) = 0 at h0
      exact ⟨MvPolynomial.eval z (w 2) * MvPolynomial.eval z (F 0) *
        MvPolynomial.eval z (F 1), by
          have := mul_pos (hw 2 z) (mul_pos_of_neg_of_neg (hn 0 (by decide)) (hn 1 (by decide)))
          simpa only [mul_assoc] using this, by
          rw [← hrot]
          ext <;> simp [V, X, fieldValue, E, h0, z, p, mul_assoc]⟩
  constructor
  · intro p hp
    rw [g.edge_partition] at hp
    obtain ⟨e, r, hr, rfl⟩ := mem_iUnion.mp hp
    obtain ⟨a, ha, hva⟩ := htan e r hr
    let p := g.edge e r
    have hd (i : Fin 3) : deriv (fun y ↦ factor s i (p.1, y)) p.2 =
        (ChebyshevGeometry.gradient s i p).2 := by
      have h := (hdiff i).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      exact h.deriv
    have hvA : (ChebyshevGeometry.gradient s 0 p).2 = 2 * p.2 := by
      rw [← hd]
      change deriv (fun y ↦ ChebyshevData.q s p.1 + y ^ 2 - 1) p.2 = _
      simp
    have hvB : (ChebyshevGeometry.gradient s 1 p).2 = deriv (ChebyshevData.H s) p.2 := by
      rw [← hd]
      change deriv (fun y ↦ ChebyshevData.q s p.1 + ChebyshevData.H s y - 1) p.2 = _
      have hh : DifferentiableAt ℝ (ChebyshevData.H s) p.2 := by
        unfold ChebyshevData.H
        fun_prop
      exact ((hh.hasDerivAt.const_add _).sub_const 1).deriv
    have hvC : (ChebyshevGeometry.gradient s 2 p).2 = -1 := by
      rw [← hd]
      change deriv (fun y ↦ ChebyshevData.bottomLevel - y) p.2 = -1
      exact ((hasDerivAt_id p.2).const_sub _).deriv
    have hheight := (ChebyshevData.heightControl s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    generalize hi : g.active e = i at hva
    fin_cases i
    · right
      have hc := g.edge_other_negative e r hr 2 (by rw [hi]; decide)
      change ChebyshevData.bottomLevel - p.2 < 0 at hc
      refine ⟨by linarith, ?_⟩
      change (V (g.edge e r)).1 < 0
      rw [hva]
      change a * -(ChebyshevGeometry.gradient s 0 p).2 < 0
      rw [hvA]
      have : 0 < p.2 := by dsimp [ChebyshevData.bottomLevel] at hc; linarith
      exact mul_neg_of_pos_of_neg ha (neg_neg_of_pos (mul_pos (by norm_num) this))
    · right
      have hc := g.edge_other_negative e r hr 2 (by rw [hi]; decide)
      change ChebyshevData.bottomLevel - p.2 < 0 at hc
      refine ⟨by linarith, ?_⟩
      change (V (g.edge e r)).1 < 0
      rw [hva]
      change a * -(ChebyshevGeometry.gradient s 1 p).2 < 0
      rw [hvB]
      have hbottom : ChebyshevData.bottomLevel ≤ p.2 := by linarith
      exact mul_neg_of_pos_of_neg ha (neg_neg_of_pos (hheight p.2 hbottom))
    · left
      have hc := g.edge_factor_zero e r ⟨hr.1.le, hr.2.le⟩
      rw [hi] at hc
      change ChebyshevData.bottomLevel - p.2 = 0 at hc
      refine ⟨by linarith, ?_⟩
      change 0 < (V (g.edge e r)).1
      rw [hva]
      change 0 < a * -(ChebyshevGeometry.gradient s 2 p).2
      simpa [hvC] using ha
  · intro e
    have hV : ContDiff ℝ 1 V :=
      E.contDiff.comp (((polynomialJacobian X).1.of_le (by simp)).comp E.symm.contDiff)
    obtain ⟨a, Uc, Ua, hUc, hUa, hcU, haU, hc, hca, ha0, ha1, hapos, hVa⟩ :=
      regularArcSpeed (g.edge e) V
        (fun r hr ↦ (g.edge_smooth e r hr).of_le (by simp)) (g.edge_regular e) hV
        (by rw [g.edge_start]; exact hzero e)
        (by rw [g.edge_finish]; exact hzero (next e)) (by
          intro r hr
          obtain ⟨a, ha, hva⟩ := htan e r hr
          obtain ⟨b, hb, hvb⟩ := g.edge_oriented e r ⟨hr.1.le, hr.2.le⟩
          exact ⟨a / b, div_pos ha hb, by rw [hvb, smul_smul, div_mul_cancel₀ a hb.ne', hva]⟩)
    obtain ⟨_, _, _, θ, _, _, _, _, hinj, _, hrange, hode, hbot, htop, _⟩ :=
      regularArcOrbit (g.edge e) a V Uc Ua hUc hUa hcU haU hc hca
        (g.edge_injective e) (g.edge_regular e) ha0 ha1 hapos hVa
    exact ⟨g.edge e ∘ θ, hinj, hrange, hode,
      by simpa only [g.edge_start] using hbot, by simpa only [g.edge_finish] using htop⟩

end Hilbert16
