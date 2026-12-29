/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-! # Arithmetic for the recursion and eighth-power exponent -/

@[expose] public section
namespace FourierBank

namespace FourierM8Exponent

/-- Logarithmic price propagation allowing the extra factor `y` in the bound for `n`. -/
theorem diagonal_price_propagation (x y c h q j t n b a d z : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 1 ≤ c)
    (_hh0 : 0 ≤ h) (hh : h ≤ c * x)
    (_hq0 : 0 ≤ q) (hq : q ≤ c * x)
    (hj0 : 0 ≤ j) (hj : j ≤ c * x ^ 4 * y)
    (_ht0 : 0 ≤ t) (ht : t ≤ c + (q + 2) * j + c * x ^ 2 * y)
    (_hn0 : 0 ≤ n) (hn : n ≤ c + c * x ^ 4 * y + c * x ^ 2 * y * t)
    (_hb0 : 0 ≤ b) (hb : b ≤ (h + 1) * j)
    (ha0 : 0 ≤ a) (ha : a ≤ c + 2 * n + 2 * b)
    (hd : d ≤ c * x ^ 2 * y)
    (hz : z ≤ c + h * a + d) : z ≤ 21*c^4*x^8*y^2 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hxp : ∀ (i k : ℕ), i≤k → x^i≤x^k := fun i k hk => pow_le_pow_right₀ hx hk
  have hcp : ∀ (i k : ℕ), i≤k → c^i≤c^k := fun i k hk => pow_le_pow_right₀ hc hk
  have hyp : ∀ (i k : ℕ), i≤k → y^i≤y^k := fun i k hk => pow_le_pow_right₀ hy hk
  have hc1x : 1 ≤ c*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hx)]
  have hq' : q+2 ≤ 3*c*x := by linarith
  have hh' : h+1 ≤ 2*c*x := by linarith
  have hprod : (q+2)*j ≤ 3*c*x*(c*x^4*y) := by
    gcongr
  have mono (i j k i' j' k' : ℕ) (hi : i ≤ i') (hj' : j ≤ j') (hk : k ≤ k') :
      c^i*x^j*y^k ≤ c^i'*x^j'*y^k' :=
    mul_le_mul (mul_le_mul (hcp i i' hi) (hxp j j' hj') (by positivity) (by positivity))
      (hyp k k' hk) (by positivity) (by positivity)
  have ha1 : c ≤ c^2*x^5*y := by
    simpa using mono 1 0 0 2 5 1 (by omega) (by omega) (by omega)
  have ha2 : c*x^2*y ≤ c^2*x^5*y := by
    simpa using mono 1 2 1 2 5 1 (by omega) (by omega) (by omega)
  have ht' : t ≤ 5*c^2*x^5*y := by nlinarith only [ht,hprod,ha1,ha2]
  have hnp : c*x^2*y*t ≤ c*x^2*y*(5*c^2*x^5*y) :=
    mul_le_mul_of_nonneg_left ht' (by positivity)
  have hn1 : c ≤ c^3*x^7*y^2 := by
    simpa using mono 1 0 0 3 7 2 (by omega) (by omega) (by omega)
  have hn2 : c*x^4*y ≤ c^3*x^7*y^2 := by
    simpa using mono 1 4 1 3 7 2 (by omega) (by omega) (by omega)
  have hn' : n ≤ 7*c^3*x^7*y^2 := by nlinarith only [hn,hnp,hn1,hn2]
  have hbp : (h+1)*j ≤ 2*c*x*(c*x^4*y) := by gcongr
  have hb1 : c^2*x^5*y ≤ c^3*x^7*y^2 := by
    simpa using mono 2 5 1 3 7 2 (by omega) (by omega) (by omega)
  have hb' : b ≤ 2*c^3*x^7*y^2 := by nlinarith only [hb,hbp,hb1]
  have ha' : a ≤ 19*c^3*x^7*y^2 := by linarith only [ha,hn1,hn',hb']
  have hzp : h*a ≤ c*x*(19*c^3*x^7*y^2) := by gcongr
  have hz1 : c ≤ c^4*x^8*y^2 := by
    simpa using mono 1 0 0 4 8 2 (by omega) (by omega) (by omega)
  have hz2 : c*x^2*y ≤ c^4*x^8*y^2 := by
    simpa using mono 1 2 1 4 8 2 (by omega) (by omega) (by omega)
  nlinarith only [hz,hzp,hz1,hz2,hd]

/-- Scalar price propagation, with `j,t,n,b,a,d` the positive logarithmic
charges for J+1, test count, N0+2, grouped count, recursion factor and D0.
The input estimates are the individual counting steps of the M8 proof. -/
theorem price_propagation (x y c h q j t n b a d z : ℝ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 1 ≤ c)
    (_hh0 : 0 ≤ h) (hh : h ≤ c * x)
    (_hq0 : 0 ≤ q) (hq : q ≤ c * x)
    (hj0 : 0 ≤ j) (hj : j ≤ c * x ^ 4 * y)
    (_ht0 : 0 ≤ t) (ht : t ≤ c + (q + 2) * j + c * x ^ 2 * y)
    (_hn0 : 0 ≤ n) (hn : n ≤ c + c * x ^ 4 + c * x ^ 2 * y * t)
    (_hb0 : 0 ≤ b) (hb : b ≤ (h + 1) * j)
    (ha0 : 0 ≤ a) (ha : a ≤ c + 2 * n + 2 * b)
    (hd : d ≤ c * x ^ 2 * y)
    (hz : z ≤ c + h * a + d) : z ≤ 21*c^4*x^8*y^2 := by
  have hxy : c * x ^ 4 ≤ c * x ^ 4 * y := le_mul_of_one_le_right (by positivity) hy
  exact diagonal_price_propagation x y c h q j t n b a d z hx hy hc _hh0 hh _hq0 hq
    hj0 hj _ht0 ht _hn0 (hn.trans (by linarith only [hxy])) _hb0 hb ha0 ha hd hz

/-- Actual recursion from the vacuous deepest base, including the additive
D0 allowance: no multiplicative factor is assumed for the final step. -/
theorem recursion_closed (v : ℕ → ℝ) (A D0 : ℝ)
    (hA : 0 ≤ A) (_hD : 0 ≤ D0) (h0 : v 0 ≤ 0)
    (h_nonneg : ∀ k, 0 ≤ v k)
    (hstep : ∀ k, v (k + 1) ≤ A * (v k + D0)) :
    ∀ k,v k+D0≤(A+1)^k*D0 := by
  intro k
  induction k with
  | zero => simpa using add_le_add_right h0 D0
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_left ih hA
    calc
      v (k+1)+D0 ≤ A*(v k+D0)+D0 := by linarith [hstep k]
      _ ≤ A*(v k+D0)+(v k+D0) := by linarith [h_nonneg k]
      _ = (A+1)*(v k+D0) := by ring
      _ ≤ (A+1)*((A+1)^k*D0) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (A+1)^(k+1)*D0 := by rw [pow_succ]; ring

/-- Converts the recurrence into the logarithmic budget used by the paper. -/
theorem recurrence_log (v : ℕ → ℝ) (A D0 : ℝ) (k : ℕ)
    (hA : 0 ≤ A) (hD : 1 ≤ D0) (h0 : v 0 ≤ 0)
    (h_nonneg : ∀ i, 0 ≤ v i)
    (hstep : ∀ i, v (i + 1) ≤ A * (v i + D0)) :
    Real.log (2+v k)≤Real.log 3+(k:ℝ)*Real.log (A+1)+Real.log D0 := by
  have hD0 : 0≤D0 := by linarith
  have hbound := recursion_closed v A D0 hA hD0 h0 h_nonneg hstep k
  have hpow : 1≤(A+1)^k := one_le_pow₀ (by linarith)
  have hprod : 1≤(A+1)^k*D0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hD)]
  have hle : 2+v k≤3*((A+1)^k*D0) := by linarith
  have hpos : 0<2+v k := by linarith [h_nonneg k]
  calc
    _ ≤ Real.log (3*((A+1)^k*D0)) := Real.log_le_log hpos hle
    _ = _ := by
      rw [Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring

/-- Logarithmic inversion of the defect estimate.  `L` is log of the
large scaled defect; the conclusion is the eighth power of the lower bound. -/
theorem invert_m8 (M C L : ℝ) (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hL : Real.exp 1 ≤ L)
    (h : L ≤ C * M ^ 8 * (Real.log (2 * M)) ^ 2) :
    L/(4*C*(Real.log L)^2)≤M^8 := by
  have hM0 : 0<M := by linarith
  have hC0 : 0<C := by linarith
  have hL0 : 0<L := (Real.exp_pos 1).trans_le hL
  have hL1 : 1≤L := (by linarith [Real.exp_one_gt_two] : (1:ℝ)≤Real.exp 1).trans hL
  have hlogL : 1≤Real.log L := by
    calc
      _ = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hL
  have hden : 0<4*C*(Real.log L)^2 := by positivity
  apply (div_le_iff₀ hden).2
  by_cases hm : L≤M
  · have hm8 : M≤M^8 := by
      simpa using (pow_le_pow_right₀ hM (show 1≤(8:ℕ) by omega))
    have hd1 : 1≤4*C*(Real.log L)^2 := by
      have h1 : 1≤(Real.log L)^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hlogL) (sub_nonneg.mpr hlogL)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr h1)]
    exact hm.trans
        (hm8.trans (by nlinarith [mul_nonneg (pow_nonneg hM0.le 8) (sub_nonneg.mpr hd1)]))
  · have hm' : M≤L := le_of_not_ge hm
    have hl2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hlm : Real.log M≤Real.log L := Real.log_le_log hM0 hm'
    have hl2m : Real.log (2*M)≤2*Real.log L := by
      rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hM0.ne']
      linarith
    have hlog2M : 0≤Real.log (2*M) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (2*M))^2≤(2*Real.log L)^2 :=
      (sq_le_sq₀ hlog2M (by linarith)).mpr hl2m
    have hright := mul_le_mul_of_nonneg_left hsq (by positivity : 0≤C*M^8)
    nlinarith only [h,hright]

/-- The positive logarithm envelope used in price propagation is within a
factor of two of log(2M), with no large-M qualification. -/
theorem log_envelope (M : ℝ) (hM : 1 ≤ M) :
    1≤Real.log (4*M) ∧ Real.log (4*M)≤2*Real.log (2*M) := by
  have hM0 : 0<M := by linarith
  constructor
  · have he : Real.exp 1≤4*M := by linarith [Real.exp_one_lt_three]
    calc
      _ = Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) he
  · have hl : Real.log 2≤Real.log (2*M) := Real.log_le_log (by norm_num) (by linarith)
    rw [show 4*M=2*(2*M) by ring, Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity)]
    linarith

/-- Handles the exact ceiling in both retained-size thresholds R and N0. -/
theorem log_capacity_ceiling (E : ℝ) (hE : 0 ≤ E) :
    Real.log ((⌈20 / Real.exp (-E)⌉₊ : ℕ) + (2:ℝ)) ≤ E+22 := by
  have hexp : 1≤Real.exp E := by simpa using Real.exp_le_exp.mpr hE
  have hceil := Nat.ceil_lt_add_one (show 0≤20/Real.exp (-E) by positivity)
  rw [Real.exp_neg,div_inv_eq_mul] at hceil
  have hbound : ((⌈20/Real.exp (-E)⌉₊ : ℕ):ℝ)+2≤23*Real.exp E := by
      rw [Real.exp_neg,div_inv_eq_mul]; linarith
  have hpos : 0<((⌈20/Real.exp (-E)⌉₊ : ℕ):ℝ)+2 := by positivity
  calc
    _ ≤ Real.log (23*Real.exp E) := Real.log_le_log hpos hbound
    _ = Real.log 23+E := by rw [Real.log_mul (by norm_num : (23:ℝ)≠0) (by positivity),Real.log_exp]
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<23)]

/-- Derives the grouped correction count logarithm from its literal power. -/
theorem log_grouped_count (J : ℝ) (h : ℕ) :
    Real.log ((J+1)^(h+1))=((h:ℝ)+1)*Real.log (J+1) := by
  rw [Real.log_pow]
  simp

/-- Bounds the actual recursive coefficient 64(N+2)^2 B^2+B, plus one,
by a single logarithmic expression. -/
theorem log_recursion_factor (N B : ℝ) (hN : 0 ≤ N) (hB : 1 ≤ B) :
    Real.log (64*(N+2)^2*B^2+B+1)≤66+2*Real.log (N+2)+2*Real.log B := by
  have hN2 : 1≤(N+2)^2 := by nlinarith
  have hB2 : B≤B^2 := by nlinarith
  have hprod : B^2≤(N+2)^2*B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hN2) (sq_nonneg B)]
  have hprod1 : 1≤(N+2)^2*B^2 := by linarith
  have hbound : 64*(N+2)^2*B^2+B+1≤66*((N+2)^2*B^2) := by linarith
  have hn : 0<N+2 := by linarith
  have hb : 0<B := by linarith
  have hp : 0<64*(N+2)^2*B^2+B+1 := by positivity
  calc
    _ ≤ Real.log (66*((N+2)^2*B^2)) := Real.log_le_log hp hbound
    _ = Real.log 66+2*Real.log (N+2)+2*Real.log B := by
      rw [Real.log_mul (by norm_num : (66:ℝ)≠0) (by positivity),Real.log_mul (by positivity)
          (by positivity),Real.log_pow,Real.log_pow]
      norm_num
      ring
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<66)]

end FourierM8Exponent

end FourierBank
