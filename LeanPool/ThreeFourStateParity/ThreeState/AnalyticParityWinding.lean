/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.AnalyticExponentialWinding

/-! # C.4: conjugation symmetry and opposite real-axis signs -/

@[expose] public section

noncomputable section
open Set Filter Matrix
open scoped Topology Norms.Operator

namespace C153.C4
open C153.AnnularLogLift C153.AnnularPhaseTopology

private theorem circuit_reflect (t : ℝ) : circuit (-t) = star (circuit t) := by
  apply Complex.ext <;> simp [circuit, period, Complex.mul_re, Complex.mul_im]

private theorem circle_norm (t : ℝ) : ‖Complex.exp (circuit t)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [circuit, period, Complex.mul_re, Complex.mul_im]

private theorem circle_half : Complex.exp (circuit (1/2 : ℝ)) = -1 := by
  have he : circuit (1/2 : ℝ) = (Real.pi : ℂ) * Complex.I := by
    simp only [circuit, period, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [he, Complex.exp_pi_mul_I]

private theorem circuit_half_shift :
    circuit (-(1/2 : ℝ)) + (1 : ℤ) • period = circuit (1/2 : ℝ) := by
  simp only [circuit, one_zsmul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem imag_deck (v : ℤ) : (v • period).im = 2 * (v : ℝ) * Real.pi := by
  simp [period, zsmul_eq_mul, Complex.mul_im, Complex.mul_re]
  ring

private theorem normalized_symm {p : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → p (star z) = star (p z)) :
    ∀ z : ℂ, ‖z‖ = 1 → normalized p (star z) = star (normalized p z) := by
  have h₁ : star (p 1) = p 1 := by simpa using (h 1 (by norm_num)).symm
  intro z hz
  rw [normalized, normalized, h z hz, star_div₀, h₁]

private theorem normalized_negative_at_parity {p : ℂ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → p (star z) = star (p z))
    (hpos : 0 < (p 1).re) (hneg : (p (-1)).re < 0) :
    (normalized p (-1)).re < 0 := by
  have hb : star (p 1) = p 1 := by simpa using (h 1 (by norm_num)).symm
  have hi : (p 1).im = 0 := by
    have hh := congrArg Complex.im hb
    change -(p 1).im = (p 1).im at hh
    linarith
  have hr : p 1 = ((p 1).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hi
  have hh : (normalized p (-1)).re = (p (-1)).re / (p 1).re := by
    unfold normalized
    conv_lhs => rw [hr]
    exact Complex.div_ofReal_re _ _
  rw [hh]
  exact div_neg_of_neg_of_pos hneg hpos

/-- Reflection of the normalized analytic logarithm on the imaginary axis.
Uniqueness of the covering-map lift fixes the branch at the true base point. -/
private theorem logarithm_reflects_on_circle {ρ : ℝ} (hρ : 0 < ρ) (T N : ℂ → ℂ)
    (hN : ContinuousOn N (strip ρ)) (hN0 : N 0 = 0)
    (hNexp : ∀ t ∈ strip ρ, Complex.exp (N t) = T (Complex.exp t))
    (hT : ∀ z : ℂ, ‖z‖ = 1 → T (star z) = star (T z)) :
    ∀ x : ℝ, N (circuit (-x)) = star (N (circuit x)) := by
  have hcont : Continuous (fun x : ℝ => N (circuit x)) :=
    hN.comp_continuous continuous_circuit (fun t => circuit_mem_strip hρ t)
  have hrefl (x : ℝ) : Complex.exp (N (circuit (-x))) = Complex.exp (star (N (circuit x))) := by
    rw [hNexp _ (circuit_mem_strip hρ (-x)), circuit_reflect]
    calc
      T (Complex.exp (star (circuit x))) = T (star (Complex.exp (circuit x))) :=
        congrArg T (show Complex.exp (star (circuit x)) = _ from Complex.exp_conj (circuit x))
      _ = star (T (Complex.exp (circuit x))) := hT _ (circle_norm x)
      _ = star (Complex.exp (N (circuit x))) := by rw [hNexp _ (circuit_mem_strip hρ x)]
      _ = Complex.exp (star (N (circuit x))) := (show Complex.exp (star (N (circuit x))) = _
        from Complex.exp_conj (N (circuit x))).symm
  have h0 : N (circuit (-(0 : ℝ))) = star (N (circuit 0)) := by simp [circuit, hN0]
  intro x
  exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn
    (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ))
    (hcont.comp continuous_neg).continuousOn (Complex.continuous_conj.comp hcont).continuousOn
    (fun t _ => Subtype.ext (hrefl t)) (mem_univ (0 : ℝ)) h0 (mem_univ x)

/-- C.4 sign criterion: conjugation symmetry on the circle, positive real
value at 1 and negative real value at -1 give odd topological winding.
The input scalar need not be normalized. -/
theorem annularWinding_odd_of_opposite_parity_signs {ρ : ℝ}
    (hρ : 0 < ρ) (p : ℂ → ℂ)
    (hp : AnalyticOnNhd ℂ p (annulus ρ)) (hp0 : ∀ z ∈ annulus ρ, p z ≠ 0)
    (hconj : ∀ z : ℂ, ‖z‖ = 1 → p (star z) = star (p z))
    (hpos : 0 < (p 1).re) (hneg : (p (-1)).re < 0) :
    Odd (annularWinding hρ p hp hp0) := by
  obtain ⟨N, hN, hN0, hNexp⟩ := exists_normalized_analytic_lift hρ (normalized p)
    (normalized_analytic hp) (normalized_ne_zero hρ hp0) (normalized_one hρ hp0)
  obtain ⟨w, hw⟩ := exists_integer_deck_increment hρ (normalized p) N hN.continuousOn hNexp
  have hw1 : N period = w • period := by
    simpa [hN0] using hw 0 (zero_mem_strip hρ) (1 : ℤ)
  have hread : annularWinding hρ p hp hp0 = w :=
    winding_eq_deck_integer hρ (normalized p) (normalized_analytic hp).continuousOn
      (normalized_ne_zero hρ hp0) (normalized_one hρ hp0)
      N hN.continuousOn hN0 hNexp w hw1
  have he := hw (circuit (-(1/2 : ℝ))) (circuit_mem_strip hρ _) (1 : ℤ)
  rw [circuit_half_shift, logarithm_reflects_on_circle hρ (normalized p) N hN.continuousOn
    hN0 hNexp (normalized_symm hconj), one_zsmul] at he
  have him := congrArg Complex.im he
  simp only [Complex.add_im, imag_deck] at him
  change (N (circuit (1/2 : ℝ))).im = -(N (circuit (1/2 : ℝ))).im +
    2 * (w : ℝ) * Real.pi at him
  have him' : (N (circuit (1/2 : ℝ))).im = (w : ℝ) * Real.pi := by linarith
  have hx : Complex.exp (N (circuit (1/2 : ℝ))) = normalized p (-1) := by
    rw [hNexp _ (circuit_mem_strip hρ _), circle_half]
  have hnr : (Complex.exp (N (circuit (1/2 : ℝ)))).re < 0 := by
    rw [hx]
    exact normalized_negative_at_parity hconj hpos hneg
  rw [hread]
  by_contra hn
  have heven := Int.not_odd_iff_even.mp hn
  rw [Complex.exp_re, him', Real.cos_int_mul_pi, heven.neg_one_zpow, mul_one] at hnr
  exact (not_lt_of_ge (Real.exp_pos _).le) hnr

/-- Exact C.4 contradiction, including the lost-mass sign convention:
only nonnegative initial real-axis value is needed at z=1. Nonvanishing
and conjugation symmetry upgrade it to positive before the winding step. -/
theorem analytic_exp_eigenvalue_negative_parity_impossible {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 < ρ) (G : ℂ → Matrix (Fin q) (Fin q) ℂ) (p : ℂ → ℂ)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ))
    (hp : AnalyticOnNhd ℂ p (annulus ρ))
    (he : ∀ z ∈ annulus ρ,
      (Matrix.scalar (Fin q) (p z) - NormedSpace.exp (G z)).det = 0)
    (hconj : ∀ z : ℂ, ‖z‖ = 1 → p (star z) = star (p z))
    (hnonneg : 0 ≤ (p 1).re) (hneg : (p (-1)).re < 0) : False := by
  have hp0 (z : ℂ) (hz : z ∈ annulus ρ) : p z ≠ 0 :=
    exponential_eigenvalue_ne_zero _ _ (he z hz)
  have hpos : 0 < (p 1).re := by
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    have hb : star (p 1) = p 1 := by simpa using (hconj 1 (by norm_num)).symm
    have hi := congrArg Complex.im hb
    change -(p 1).im = (p 1).im at hi
    apply hp0 1 (one_mem_annulus hρ)
    apply Complex.ext
    · simpa using h0.symm
    · simp
      linarith
  have ho := annularWinding_odd_of_opposite_parity_signs hρ p hp hp0 hconj hpos hneg
  rw [analytic_exp_eigenvalue_winding_zero hρ G p hG hp hp0 he] at ho
  simp at ho


end C153.C4
