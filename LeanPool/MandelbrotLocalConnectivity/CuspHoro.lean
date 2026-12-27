/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CuspLift
public import LeanPool.MandelbrotLocalConnectivity.Cusps

/-!
# Disjoint horoballs at different finite ends

Absolute height bound from [Jas26b, Lemma 6.1(c)].
-/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb

/-- a self-map of the disk that fixes `0` with derivative of modulus one is a rotation -/
lemma rotation {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (h0 : F 0 = 0)
    (hF : ∀ t : ℂ, ‖t‖ < 1 → ‖F t‖ ≤ ‖t‖) (h1 : ‖deriv F 0‖ = 1) :
    ∀ t : ℂ, ‖t‖ < 1 → F t = deriv F 0 * t :=
  by
  set Q := dslope F 0 with hQ
  have hQd : DifferentiableOn ℂ Q (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hd
  have hQe : ∀ u, F u = u * Q u := fun u =>
    by
    have := sub_smul_dslope F 0 u
    simpa [h0] using this.symm
  have hQ0 : Q 0 = deriv F 0 := dslope_same _ _
  have hQc : EqOn Q (Function.const ℂ (Q 0)) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
      isOpen_ball hQd (mem_ball_self one_pos) fun u hu =>
      by
      change ‖Q u‖ ≤ ‖Q 0‖
      rcases eq_or_ne u 0 with rfl | h
      · exact le_rfl
      · have h2 := hF u (by simpa using hu)
        rw [hQe, norm_mul] at h2
        rw [hQ0, h1]
        exact le_of_mul_le_mul_left (by rw [mul_one]; exact h2) (norm_pos_iff.2 h)
  intro t ht
  rw [hQe, hQc (by simpa using ht), mul_comm, ← hQ0]; rfl

/-- the two normal forms of the covering at a puncture agree up to a rotation -/
theorem Cusp.eq_chart {E : Set ℂ} {w : ℂ} (hw : w ∈ E) {p : ℍ → ℂ} (h : Cusp Eᶜ w p) {q : ℂ → ℂ}
    (hq : _root_.MLC.Cusp.CuspChart E w q) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ z : ℍ, p z = q (κ * ee z) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have hφE : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → φ z ∉ E := fun t ht h0 => by
    obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
    rw [← h4]; exact h.maps z
  obtain ⟨F, f1, f2, -, f4, f5, f6, f7, f8⟩ := hq.compare hw h1 h2 hφE
  obtain ⟨L, τ, -, l2, l3, l4, l5⟩ := h.exists_L hq.diff hq.deriv_ne hq.zero fun t ht h0 =>
      hq.maps t (by simpa using ht) h0
  -- the derivative of `q` at `0`
  have hG : HasDerivAt (fun t => t * ee (τ t)) (ee (τ 0)) 0 := by
    have e1 : HasDerivAt (fun t => ee (τ t)) (deriv (fun t => ee (τ t)) 0) 0 :=
      (DifferentiableAt.comp (0 : ℂ) (differentiable_ee _) (l3.differentiableAt (ball_mem_nhds _
          one_pos))).hasDerivAt
    simpa using (hasDerivAt_id (0 : ℂ)).fun_mul e1
  have hφ0 : HasDerivAt φ (deriv φ 0) (0 * ee (τ 0)) := by
    rw [zero_mul]; exact (h1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hcomp : HasDerivAt (fun t => φ (t * ee (τ t))) (deriv φ 0 * ee (τ 0)) 0 :=
    HasDerivAt.comp (h₂ := φ) (h := fun t => t * ee (τ t)) (0 : ℂ) hφ0 hG
  have hev : (fun t => φ (t * ee (τ t))) =ᶠ[𝓝 0] q := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht
    rcases eq_or_ne t 0 with rfl | h0
    · rw [zero_mul, h2, hq.zero]
    · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
      rw [← l2, h4, l4, ee_add]
  have hq' : deriv q 0 = deriv φ 0 * ee (τ 0) := (hcomp.congr_of_eventuallyEq hev.symm).deriv
  have hτ : ‖ee (τ 0)‖ ≤ 1 := by
    rw [norm_ee, Real.exp_le_one_iff]
    have := l5 0 (by simp); have := Real.pi_pos
    have := mul_nonneg (by positivity : 0 ≤ 2 * π) (l5 0 (by simp)); linarith
  have hF1 : ‖deriv F 0‖ = 1 := by
    refine le_antisymm f7 ?_
    have e1 := congrArg norm f8
    rw [norm_mul, hq', norm_mul] at e1
    have e2 : 0 < ‖deriv φ 0‖ := norm_pos_iff.2 h3
    have e3 : 1 = ‖ee (τ 0)‖ * ‖deriv F 0‖ := by
      refine mul_left_cancel₀ e2.ne' ?_
      rw [mul_one, ← mul_assoc]; exact e1
    nlinarith [norm_nonneg (deriv F 0)]
  have hrot := rotation f1 f5 (fun t ht => f6 t (by simpa using ht)) hF1
  refine ⟨deriv F 0, hF1, fun z => ?_⟩
  rw [h4, ← f4 _ (ee_mem z), hrot _ (by simpa using ee_mem z)]

/--
**Lemma 6.1(c)**, for the ends over the finite punctures: above an absolute height the horoballs
at different punctures
project to disjoint sets. -/
theorem high_disjoint (hU : _root_.MLC.Cusp.Uniformization) :
    ∃ H : ℝ,
      0 < H ∧
        ∀ E : Set ℂ,
          E.Finite →
            E.Nontrivial →
              ∀ w ∈ E,
                ∀ w' ∈ E,
                  w ≠ w' →
                    ∀ p p' : ℍ → ℂ,
                      Cusp Eᶜ w p →
                        Cusp Eᶜ w' p' → ∀ z z' : ℍ, H < z.im → H < z'.im → p z ≠ p' z' :=
  by
  obtain ⟨H, hH, hs⟩ := small_ee (_root_.MLC.Cusp.u₀_pos hU)
  refine ⟨H, hH, fun E hE hE' w hw w' hw' hne p p' hp hp' z z' hz hz' heq => ?_⟩
  obtain ⟨q, hq⟩ := hU.chart E hE hE' w hw
  obtain ⟨q', hq'⟩ := hU.chart E hE hE' w' hw'
  obtain ⟨κ, hκ, h1⟩ := hp.eq_chart hw hq
  obtain ⟨κ', hκ', h2⟩ := hp'.eq_chart hw' hq'
  refine
    Set.disjoint_left.1 (_root_.MLC.Cusp.lemma_2_1_b_disjoint hU hE hE' hw hw' hne hq hq')
      (show p z ∈ q '' ball 0 _ from ⟨κ * ee z, ?_, (h1 z).symm⟩)
      ⟨κ' * ee z', ?_, by rw [heq, h2]⟩
  · rw [mem_ball_zero_iff, norm_mul, hκ, one_mul]; exact hs z hz
  · rw [mem_ball_zero_iff, norm_mul, hκ', one_mul]; exact hs z' hz'

end MLC.FinOrb
