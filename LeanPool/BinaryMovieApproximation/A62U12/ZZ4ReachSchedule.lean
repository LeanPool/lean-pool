/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ3Bands

/-! Summing paid dyadic levels. The dyadic band δᵢ√(δᵢ/η) lies below the
rational-geometric width used here, so no asymptotic notation is needed. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Physical A62U12.Palm
/-- Geometric work scale `4ⁱ`. -/
def scale (i : ℕ) : ℝ := 4^i
/-- Level weight `(3/2)^(J-i)/2^i` in the adaptive work estimate. -/
def major (J i : ℕ) : ℝ := (3/2:ℝ)^(J-i)/(2:ℝ)^i
/-- Cost assigned to level `i`, three times its geometric work scale. -/
def pay (i : ℕ) : ℝ := 3*scale i
/-- Weight of stopping at level `i`, including all surviving mass at the terminal level. -/
def stop (J : ℕ) (c : ℕ → ℝ) (i : ℕ) := if i=J then survival c i else survival c i*(1-c i)
theorem actual_width_le (J i : ℕ) (hi : i ≤ J) :
    (1/(2:ℝ)^i)*Real.sqrt ((2:ℝ)^J/(2:ℝ)^i) ≤ major J i := by
  have e : (2:ℝ)^J/(2:ℝ)^i = (2:ℝ)^(J-i) := by
    conv_lhs => rw [←Nat.sub_add_cancel hi,pow_add]; field_simp
  have h : Real.sqrt 2 ≤ (3/2:ℝ) := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have sqr (k : ℕ) : Real.sqrt ((2:ℝ)^k) = (Real.sqrt 2)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [e,sqr]; unfold major
  simpa [div_eq_mul_inv,mul_comm] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) h
      (J-i)) (show 0≤((2:ℝ)^i)⁻¹ by positivity)

theorem small_losses (J i : ℕ) (hi : i ≤ J) :
    d (4*J) ≤ 1/scale i ∧ 1/scale i ≤ major J i := by
  have a := d_anti (show 2*i ≤ 4*J by omega)
  have hs : d (2*i)=1/scale i := by
    norm_num [d,scale,pow_mul]
    rw [one_div,inv_pow]
  have hi2 : (2:ℝ)^i ≤ 4^i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have hm : 1 ≤ (3/2:ℝ)^(J-i) := one_le_pow₀ (by norm_num)
  refine ⟨a.trans_eq hs,?_⟩
  rw [scale,major]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa using hi2.trans (le_mul_of_one_le_left (by positivity) hm)

theorem surv_bounds (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (i : ℕ) :
    0 ≤ survival c i ∧ survival c i ≤ 1 := by
  induction i with
  | zero => simp [survival]
  | succ i ih =>
    rw [survival,Finset.prod_range_succ]; change 0 ≤ survival c i*c i ∧ survival c i*c i ≤ 1
    exact ⟨mul_nonneg ih.1 (hc i).1,(mul_le_of_le_one_right ih.1 (hc i).2).trans ih.2⟩

theorem endpoint_schedule (J : ℕ) (c : ℕ → ℝ) (w : ℕ → ℝ) :
    (∑ l : Fin (J+1), stop J c l.val * workPrefix w l.val) =
      ∑ i ∈ Finset.range (J+1), survival c i*w i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => stop J c i * workPrefix w i),Finset.sum_range_succ]
  have p : (∑ x ∈ Finset.range J, stop J c x * workPrefix w x) =
      ∑ x ∈ Finset.range J, survival c x*(1-c x)*workPrefix w x :=
    Finset.sum_congr rfl fun x hx => by simp [stop,(Finset.mem_range.mp hx).ne]
  rw [p,show stop J c J=survival c J by simp [stop]]; exact adaptive_prefix_payment c w J

theorem geometric_payment (J : ℕ) :
    (∑ i ∈ Finset.range J, (2:ℝ)^i * (3/2:ℝ)^(J-i)) ≤ 3*(2:ℝ)^J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have e := Finset.sum_congr (s₁:=Finset.range J) rfl fun i hi =>
      show (2:ℝ)^i * (3/2:ℝ)^(J+1-i) = ((2:ℝ)^i*(3/2:ℝ)^(J-i))*(3/2) by
        rw [show J+1-i=(J-i)+1 by have := Finset.mem_range.mp hi; omega,pow_succ]; ring
    rw [e,←Finset.sum_mul,show J+1-J=1 by omega,pow_one,pow_succ]
    linarith only [ih]

theorem dyadic_sum (J : ℕ) (mass : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (zero : mass 0 = 1) (reach : ∀ i < J, mass (i + 1) ≤ H * major J i) :
    (∑ i ∈ Finset.range (J+1), mass i*pay i) ≤ (3+36*H)*(2:ℝ)^J := by
  rw [Finset.sum_range_succ']; simp only [zero,pay,scale,pow_zero,mul_one,one_mul]
  have eq (i : ℕ) : (H*major J i)*(3*(4:ℝ)^(i+1)) =
      (36/3*H) * ((2:ℝ)^i*(3/2:ℝ)^(J-i)) := by
    unfold major; rw [pow_succ,show (4:ℝ)=(2:ℝ)*2 by norm_num,mul_pow]; field_simp; ring
  have sum := Finset.sum_le_sum (s:=Finset.range J) fun i hi =>
    (mul_le_mul_of_nonneg_right (reach i (Finset.mem_range.mp hi))
      (show 0≤3*(4:ℝ)^(i+1) by positivity)).trans_eq (eq i)
  rw [← Finset.mul_sum] at sum
  have h := mul_le_mul_of_nonneg_left (geometric_payment J) (show (0:ℝ) ≤ 36/3*H by positivity)
  have low : 1 ≤ (2:ℝ)^J := one_le_pow₀ (by norm_num)
  linarith only [sum,h,low]
end A62U12.Work
