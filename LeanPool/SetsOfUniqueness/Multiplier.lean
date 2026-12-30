/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Cutoff
import Mathlib.Algebra.Order.Chebyshev

/-!
# The multiplier (PROOF.md, 3)

For finitely many frequencies `j ∈ J` and numbers `0 < α_j ≤ 1 / 10` some `Θ` in the Wiener algebra
is `1` where `|sin (j z)| < 2 α_j` for all `j ∈ J`; its norm and the integral of
`|Θ(z)| ∑_j |sin (j z)| / α_j` over a period have absolute bounds. It is `Θ = exp (Q' - Q) P ^ 2`,
where `Q`, `Q'`, `P` are the averages over `j ∈ J` of `q_{α_j}(2 j z)`, `h_{α_j}(2 j z)` and
`r(2 j z)`. In the estimate for one window (Section 5) `Θ` takes care of the large cells.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The norm of the function `0` is `0`. -/
theorem wnorm_zero : wnorm 0 = 0 := by
  have := wnorm_smul 0 0
  simpa using this

/-- The norm of the constant function `1` is at most `1`. -/
theorem wnorm_one_le : wnorm 1 ≤ 1 := by
  obtain ⟨e, h1, he, -⟩ := exists_character 0
  have : (1 : Wiener) = e := ev_ext fun x => by rw [he x, AddCircle.fourier_zero, ev_one]
  rw [this, h1]

/-- The triangle inequality for finite sums in the Wiener algebra. -/
theorem wnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Wiener) :
    wnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wnorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wnorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The value of a finite sum is the sum of the values. -/
theorem ev_sum {ι : Type*} (s : Finset ι) (f : ι → Wiener) (x : 𝕋) :
    ev (∑ i ∈ s, f i) x = ∑ i ∈ s, ev (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, ev_add, ih, Finset.sum_insert ha]

/-- The coefficients of a finite sum are the sums of the coefficients. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Wiener) (n : ℤ) :
    coeff (∑ i ∈ s, f i) n = ∑ i ∈ s, coeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- On the circle, `m` times the point of the real number `z` is the point of `m z`. -/
theorem zsmul_coe (m : ℤ) (z : ℝ) : m • (z : 𝕋) = ((m * z : ℝ) : 𝕋) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- The function `x ↦ cos (m x)` is in the Wiener algebra, with norm at most `1`. -/
theorem exists_cos (m : ℤ) : ∃ g : Wiener, wnorm g ≤ 1 ∧
    ∀ z : ℝ, ev g (z : 𝕋) = ((Real.cos (m * z) : ℝ) : ℂ) := by
  obtain ⟨e, h1, he, -⟩ := exists_character m
  obtain ⟨e', h1', he', -⟩ := exists_character (-m)
  refine ⟨(1 / 2 : ℂ) • (e + e'), ?_, fun z => ?_⟩
  · rw [wnorm_smul]
    have := wnorm_add_le e e'
    rw [h1, h1'] at this
    norm_num; linarith
  · rw [ev_smul, ev_add, he, he', AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply,
      Complex.ofReal_cos,
      Complex.cos]
    have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e1 : 2 * (Real.pi : ℂ) * Complex.I * m * z / ((2 * Real.pi : ℝ) : ℂ) =
        ((m * z : ℝ) : ℂ) * Complex.I := by push_cast; field_simp
    have e2 : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * z / ((2 * Real.pi : ℝ) : ℂ) =
        -((m * z : ℝ) : ℂ) * Complex.I := by push_cast; field_simp
    rw [e1, e2]; ring

/-- If `r` has mean value `0`, the coefficients of the sum of the dilations `r(2 j x)`, `j ∈ J`, are
at most `‖r‖_A`: different `j` use different coefficients of `r`. -/
theorem coeff_avg (r : Wiener) (hr : coeff r 0 = 0) (J : Finset ℕ)
    (Dr : ℕ → Wiener)
    (hD : ∀ j : ℕ, ∀ n : ℤ, HasSum (fun k : ℤ => if (2 * j : ℤ) * k = n then coeff r k else 0)
      (coeff (Dr j) n)) (n : ℤ) : ‖∑ j ∈ J, coeff (Dr j) n‖ ≤ wnorm r := by
  have h1 := hasSum_sum (s := J) fun j _ => hD j n
  have h2 : ∀ k : ℤ, ‖∑ j ∈ J, (if (2 * j : ℤ) * k = n then coeff r k else 0)‖ ≤ ‖coeff r k‖ := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hr]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, norm_mul]
      have hc : (J.filter fun j : ℕ => (2 * j : ℤ) * k = n).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        have : (2 * a : ℤ) * k = (2 * b : ℤ) * k := ha.2.trans hb.2.symm
        have := mul_right_cancel₀ hk this
        omega
      have hc' : ‖((J.filter fun j : ℕ => (2 * j : ℤ) * k = n).card : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_natCast]; exact_mod_cast hc
      calc _ ≤ 1 * ‖coeff r k‖ := mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
        _ = _ := one_mul _
  rw [← h1.tsum_eq]
  exact tsum_of_norm_bounded (summable_norm_coeff r).hasSum h2

/-- (3) The multiplier: for finitely many `j > 0` and `0 < α_j ≤ 1 / 10` some `Θ` is `1` where
`|sin (j z)| < 2 α_j` for all `j`, with `‖Θ‖_A ≤ C` and `∫ |Θ(z)| ∑_j |sin (j z)| / α_j dz ≤ C` over
one period. The constant `C` is absolute. -/
theorem multiplier : ∃ C : ℝ, 0 < C ∧ ∀ (J : Finset ℕ) (α : ℕ → ℝ),
    (∀ j ∈ J, 0 < j ∧ 0 < α j ∧ α j ≤ 1 / 10) → ∃ Θ : Wiener, wnorm Θ ≤ C ∧
      (∀ z : ℝ, (∀ j ∈ J, |Real.sin (j * z)| < 2 * α j) → ev Θ (z : 𝕋) = 1) ∧
      ∫ z in (0 : ℝ)..(2 * Real.pi), ‖ev Θ (z : 𝕋)‖ * ∑ j ∈ J, |Real.sin (j * z)| / α j ≤ C := by
  obtain ⟨C₂, hC₂, hh⟩ := exists_h
  obtain ⟨r, hr0, hr1⟩ := exists_r
  set R₀ := wnorm r with hR₀
  have hR0 : 0 ≤ R₀ := wnorm_nonneg r
  refine ⟨max 1 (max (Real.exp C₂ * R₀ ^ 2) (Real.exp 9 * (2 * Real.pi * R₀ ^ 2))), by positivity,
    fun J α hJ => ?_⟩
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, wnorm_one_le.trans (le_max_left _ _), fun z _ => ev_one _, ?_⟩
    simp
  have hN : 0 < J.card := Finset.card_pos.mpr hne
  set N : ℝ := ((J.card : ℕ) : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast hN
  choose! g hg hg' using fun j (hj : j ∈ J) => hh (α j) (hJ j hj).2.1 (hJ j hj).2.2
  choose Di d1 d2 d3 using exists_dilation
  choose co c1 c2 using exists_cos
  -- the average of the `h_{α_j}`
  let Qt : Wiener := ((N⁻¹ : ℝ) : ℂ) • ∑ j ∈ J, Di (g j) (2 * j : ℤ)
  let P : Wiener := ((N⁻¹ : ℝ) : ℂ) • ∑ j ∈ J, Di r (2 * j : ℤ)
  let c : ℕ → ℝ := fun j => N⁻¹ * (1 / (2 * α j ^ 2))
  have hc0 : ∀ j, 0 ≤ c j := fun j => by simp only [c]; positivity
  let A : Wiener := ∑ j ∈ J, ((c j : ℝ) : ℂ) • co (2 * j : ℤ)
  let Qv : ℝ → ℝ := fun z => N⁻¹ * ∑ j ∈ J, qq (α j) (2 * j * z)
  let Qtv : ℝ → ℝ := fun z => N⁻¹ * ∑ j ∈ J, HH (qq (α j) (2 * j * z))
  have hNn : ‖((N⁻¹ : ℝ) : ℂ)‖ = N⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have nQt : wnorm Qt ≤ C₂ := by
    simp only [Qt]
    rw [wnorm_smul, hNn, inv_mul_le_iff₀ hN0]
    refine (wnorm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ J, C₂ := Finset.sum_le_sum fun j hj => (d1 _ _).trans (hg j hj)
      _ = N * C₂ := by rw [Finset.sum_const, nsmul_eq_mul]
  have nP : wnorm P ≤ R₀ := by
    simp only [P]
    rw [wnorm_smul, hNn, inv_mul_le_iff₀ hN0]
    refine (wnorm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ J, R₀ := Finset.sum_le_sum fun j hj => d1 _ _
      _ = N * R₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have nA : wnorm A ≤ ∑ j ∈ J, c j := by
    refine (wnorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [wnorm_smul, Complex.norm_real, Real.norm_of_nonneg (hc0 j)]
    exact mul_le_of_le_one_right (hc0 j) (c1 _)
  have evQt : ∀ z : ℝ, ev Qt (z : 𝕋) = ((Qtv z : ℝ) : ℂ) := by
    intro z
    simp only [Qt, Qtv]
    rw [ev_smul, ev_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [d2, zsmul_coe, hg' j hj]; push_cast; rfl
  have evA : ∀ z : ℝ, ev A (z : 𝕋) = ((∑ j ∈ J, c j - Qv z : ℝ) : ℂ) := by
    intro z
    simp only [A, Qv, c]
    rw [ev_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ev_smul, c2]
    unfold qq
    push_cast; ring
  obtain ⟨X, nX, evX⟩ := exists_wiener_exp Qt
  obtain ⟨E, nE, evE⟩ := exists_wiener_exp A
  let E' : Wiener := ((Real.exp (-∑ j ∈ J, c j) : ℝ) : ℂ) • E
  have nE' : wnorm E' ≤ 1 := by
    simp only [E']
    rw [wnorm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (-∑ j ∈ J, c j) * Real.exp (∑ j ∈ J, c j) :=
          mul_le_mul_of_nonneg_left (nE.trans (Real.exp_le_exp.mpr nA)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have evE' : ∀ z : ℝ, ev E' (z : 𝕋) = ((Real.exp (-Qv z) : ℝ) : ℂ) := by
    intro z
    simp only [E']
    rw [ev_smul, evE, evA, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have evX' : ∀ z : ℝ, ev X (z : 𝕋) = ((Real.exp (Qtv z) : ℝ) : ℂ) := by
    intro z; rw [evX, evQt, Complex.ofReal_exp]
  refine ⟨X * E' * (P * P), ?_, ?_, ?_⟩
  · -- the norm
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have n1 : wnorm (X * E') ≤ Real.exp C₂ := by
      refine (wnorm_mul_le _ _).trans ?_
      calc _ ≤ Real.exp C₂ * 1 :=
            mul_le_mul (nX.trans (Real.exp_le_exp.mpr nQt)) nE' (wnorm_nonneg _)
            (Real.exp_pos _).le
        _ = _ := mul_one _
    have n2 : wnorm (P * P) ≤ R₀ ^ 2 := by
      refine (wnorm_mul_le _ _).trans ?_
      rw [pow_two]; exact mul_le_mul nP nP (wnorm_nonneg _) hR0
    exact (wnorm_mul_le _ _).trans (mul_le_mul n1 n2 (wnorm_nonneg _) (Real.exp_pos _).le)
  · -- `Θ = 1`
    intro z hz
    have s1 : ∀ j ∈ J, qq (α j) (2 * j * z) ≤ 4 := by
      intro j hj
      have ha := (hJ j hj).2.1
      rw [qq_eq, show 2 * (j : ℝ) * z / 2 = j * z by ring, div_le_iff₀ (by positivity), ← sq_abs]
      nlinarith [hz j hj, abs_nonneg (Real.sin (j * z))]
    have s2 : Qtv z = Qv z := by
      simp only [Qtv, Qv]
      congr 1
      exact Finset.sum_congr rfl fun j hj => HH_eq_self (s1 j hj)
    have s3 : ev P (z : 𝕋) = 1 := by
      simp only [P]
      rw [ev_smul, ev_sum]
      have : ∀ j ∈ J, ev (Di r (2 * j : ℤ)) (z : 𝕋) = 1 := by
        intro j hj
        rw [d2, zsmul_coe]
        refine hr1 _ ?_
        have : ((2 * j : ℤ) : ℝ) * z / 2 = j * z := by push_cast; ring
        rw [this]
        have := (hJ j hj).2.2
        linarith [hz j hj]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      push_cast
      have : (J.card : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      simp only [hNdef]; push_cast
      exact inv_mul_cancel₀ this
    rw [ev_mul, ev_mul, ev_mul, s3, evX', evE', s2, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  · -- the integral
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    have hcP : ∀ n, ‖coeff P n‖ ≤ N⁻¹ * R₀ := by
      intro n
      simp only [P]
      rw [coeff_smul, coeff_sum, norm_mul, hNn]
      exact mul_le_mul_of_nonneg_left
        (coeff_avg r hr0 J (fun j => Di r (2 * j : ℤ))
          (fun j n => d3 r (2 * j : ℤ) n) n) (by positivity)
    have par := parseval_le P _ hcP
    have ptw : ∀ z : ℝ, ‖ev (X * E' * (P * P)) (z : 𝕋)‖ * ∑ j ∈ J, |Real.sin (j * z)| / α j ≤
        (Real.exp 9 * N) * ‖ev P (z : 𝕋)‖ ^ 2 := by
      intro z
      have t1 : Qtv z ≤ 9 := by
        simp only [Qtv]
        rw [inv_mul_le_iff₀ hN0]
        calc _ ≤ ∑ j ∈ J, (9 : ℝ) := Finset.sum_le_sum fun j _ => HH_le (qq_nonneg _ _)
          _ = N * 9 := by rw [Finset.sum_const, nsmul_eq_mul]
      have q0 : 0 ≤ Qv z := by
        simp only [Qv]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => qq_nonneg _ _)
      set T := ∑ j ∈ J, |Real.sin (j * z)| / α j with hT
      have T0 : 0 ≤ T := Finset.sum_nonneg fun j hj => div_nonneg (abs_nonneg _) (hJ j hj).2.1.le
      have t2 : T ^ 2 ≤ N ^ 2 * Qv z := by
        have := sq_sum_le_card_mul_sum_sq (s := J) (f := fun j : ℕ => |Real.sin (j * z)| / α j)
        refine this.trans (le_of_eq ?_)
        simp only [Qv]
        have : ∑ j ∈ J, (|Real.sin (j * z)| / α j) ^ 2 = ∑ j ∈ J, qq (α j) (2 * j * z) :=
          Finset.sum_congr rfl fun j _ => by
            rw [qq_eq, show 2 * (j : ℝ) * z / 2 = j * z by ring, div_pow, sq_abs]
        rw [this, ← hNdef, ← mul_assoc]; congr 1; field_simp
      have t3 : T ≤ N * Real.exp (Qv z) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        refine t2.trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := Real.add_one_le_exp (Qv z)
        nlinarith
      rw [ev_mul, ev_mul, ev_mul, norm_mul, norm_mul, norm_mul, evX', evE', Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have t4 : Real.exp (-Qv z) * T ≤ N := by
        calc _ ≤ Real.exp (-Qv z) * (N * Real.exp (Qv z)) :=
              mul_le_mul_of_nonneg_left t3 (Real.exp_pos _).le
          _ = N * (Real.exp (-Qv z) * Real.exp (Qv z)) := by ring
          _ = N := by rw [← Real.exp_add]; simp
      calc Real.exp (Qtv z) * Real.exp (-Qv z) * (‖ev P (z : 𝕋)‖ * ‖ev P (z : 𝕋)‖) * T
          = Real.exp (Qtv z) * (Real.exp (-Qv z) * T) * ‖ev P (z : 𝕋)‖ ^ 2 := by ring
        _ ≤ Real.exp 9 * N * ‖ev P (z : 𝕋)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (Real.exp_le_exp.mpr t1) t4
            (mul_nonneg (Real.exp_pos _).le T0) (Real.exp_pos _).le
    have cE : ∀ f : Wiener, Continuous fun z : ℝ => ev f (z : 𝕋) := fun f =>
      (continuous_ev f).comp (AddCircle.continuous_mk' (2 * Real.pi))
    calc _ ≤ ∫ z in (0 : ℝ)..(2 * Real.pi), (Real.exp 9 * N) * ‖ev P (z : 𝕋)‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun z _ => ptw z
          · refine Continuous.intervalIntegrable ?_ _ _
            refine (cE _).norm.mul (continuous_finsetSum _ fun j _ => ?_)
            exact (Real.continuous_sin.comp (by fun_prop)).abs.div_const _
          · exact (((cE P).norm.pow 2).const_mul _).intervalIntegrable _ _
      _ = (Real.exp 9 * N) * ∫ z in (0 : ℝ)..(2 * Real.pi), ‖ev P (z : 𝕋)‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (Real.exp 9 * N) * (2 * Real.pi * (N⁻¹ * R₀ * R₀)) := by
          refine mul_le_mul_of_nonneg_left (par.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
          exact mul_le_mul_of_nonneg_left nP (by positivity)
      _ = _ := by field_simp

end Uniq
