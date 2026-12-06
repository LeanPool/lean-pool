/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.EntireLaguerre
public import LeanPool.C182DirectionalRank.U22V.LaguerreProjectionError

/-! Entire continuation of the finite projected packet and Gaussian bound on
horizontal strips. The surviving Gaussian is centered at the original -b;
in particular there is no spurious order-b² cost in the growth exponent. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre Complex
/-- The entire Laguerre packet with the given finite coefficient vector. -/
def complexPacket {N : ℕ} (q : Fin (N + 1) → ℂ) (z : ℂ) := ∑ i, q i * entireLag i z

theorem projected_extension {n : ℕ} (σ : ℝ) (c : Fin (n + 1) → ℂ) (N : ℕ) (t : ℝ) :
    complexPacket (N:=N) (fun i => packetCoeff σ c i) t = projected σ c N t := by
  simp only [complexPacket,entireLag_real,projected]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => packetCoeff σ c i * ordinary i t)]

theorem complexPacket_diff {N : ℕ} (q : Fin (N + 1) → ℂ) : Differentiable ℂ (complexPacket q) := by
  unfold complexPacket
  exact Differentiable.fun_sum fun i _ => (entireLag_differentiable _).const_mul (q i)

/-- The coefficient-dependent prefactor in the bound for the entire Laguerre packet. -/
def coeffAmp {N : ℕ} (q : Fin (N + 1) → ℂ) (r : ℝ) := (∑ i, ‖q i‖) * (1-r)⁻¹ * r⁻¹^N

theorem complexPacket_bound {N : ℕ} (q : Fin (N + 1) → ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r) (h1 : r <
    1) :
    ‖complexPacket q z‖ ≤ coeffAmp q r * Real.exp (‖z‖*(r/(1-r))) := by
  let C := (1-r)⁻¹ * Real.exp (‖z‖*(r/(1-r)))
  have hc : 0≤C := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h1.le)) (Real.exp_pos _).le
  have he (i : Fin (N+1)) : ‖entireLag i z‖ ≤ C*r⁻¹^N := by
    apply (entireLag_bound i z hr h1).trans
    rw [div_eq_mul_inv,←inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hr).mpr h1.le)
        (by omega : i.val≤N)) hc
  calc
    _ ≤ ∑ i, ‖q i * entireLag i z‖ := norm_sum_le _ _
    _ ≤ (∑ i, ‖q i‖)*(C*r⁻¹^N) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
    _ = _ := by unfold coeffAmp C; ring

/-- The scaled entire Laguerre packet multiplied by a Gaussian centered at `-b`. -/
def gaussPacket {N : ℕ} (q : Fin (N + 1) → ℂ) (R b : ℝ) (z : ℂ) :=
  Complex.exp (-(R:ℂ)/2*(z+b)^2) * complexPacket q (((2*b*R:ℝ):ℂ)*z)

theorem gaussPacket_diff {N : ℕ} (q : Fin (N + 1) → ℂ) (R b : ℝ) :
    Differentiable ℂ (gaussPacket q R b) := by
  unfold gaussPacket
  exact (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (-(R:ℂ)/2*(z+b)^2)).mul
    ((complexPacket_diff q).comp (differentiable_id.const_mul _))

/-- The linear growth coefficient in the horizontal-strip bound for the scaled packet. -/
def stripSlope (b r : ℝ) := 2*b*(r/(1-r))
/-- The exponent cost per unit `R` in the Gaussian bound on the strip of half-height `H`. -/
def stripCost (b r H : ℝ) := H^2/2 + stripSlope b r*(b+H) + (stripSlope b r)^2

theorem gaussian_strip_bound {N : ℕ} (q : Fin (N + 1) → ℂ) {R b r H : ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r < 1) (x y : ℝ) (hy : |y| ≤ H) :
    ‖gaussPacket q R b ((x:ℂ)+y*I)‖ ≤ coeffAmp q r * Real.exp (R*stripCost b r H) *
      Real.exp (-(R/4)*(x+b)^2) := by
  let a := stripSlope b r
  have ha : 0≤a := by dsimp [a,stripSlope]; positivity
  have hA : 0≤coeffAmp q r := by unfold coeffAmp; positivity
  have nh : ‖(x:ℂ)+y*I‖ ≤ |x+b|+b+H := by
    have bound := norm_add_le (x:ℂ) ((y:ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at bound
    have hx : |x| ≤ |x+b|+b := by simpa [abs_of_nonneg hb] using abs_sub (x+b) b
    linarith
  have harg : ‖((2*b*R:ℝ):ℂ)*((x:ℂ)+y*I)‖*(r/(1-r)) ≤ R*a*(|x+b|+b+H) := by
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have e := mul_le_mul_of_nonneg_left nh (show 0≤(2*b*R)*(r/(1-r)) by positivity)
    dsimp [a,stripSlope]; nlinarith only [e]
  have hreal : (-(R:ℂ)/2*((x:ℂ)+y*I+b)^2).re = -R/2*(x+b)^2+R/2*y^2 := by
    simp [sq,div_ofNat_re,mul_re,mul_im]; ring
  have e2 : y^2 ≤ H^2 := by simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg y) ((abs_nonneg _).trans hy)).mpr hy
  have ga : -R/2*(x+b)^2+R/2*y^2 + R*a*(|x+b|+b+H) ≤ R*stripCost b r H + -(R/4)*(x+b)^2 := by
    have sq' := sq_nonneg (|x+b|/2-a)
    have eabs := sq_abs (x+b)
    change _ ≤ R*(H^2/2+a*(b+H)+a^2) + _
    nlinarith only [mul_nonneg hR.le sq', mul_nonneg hR.le (sub_nonneg.mpr e2),
      congrArg (fun v : ℝ => R*v) eabs]
  rw [gaussPacket,norm_mul,Complex.norm_exp,hreal]
  apply (mul_le_mul_of_nonneg_left (complexPacket_bound q _ hr h1) (Real.exp_pos _).le).trans
  calc
    _ = coeffAmp q r * Real.exp ((-R/2*(x+b)^2+R/2*y^2)+‖((2*b*R:ℝ):ℂ)*((x:ℂ)+y*I)‖*(r/(1-r)))
        := by rw [Real.exp_add (-R/2*(x+b)^2+R/2*y^2)]; ring
    _ ≤ coeffAmp q r * Real.exp (R*stripCost b r H + -(R/4)*(x+b)^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((add_le_add_right harg _).trans ga)) hA
    _ = _ := by rw [Real.exp_add]; ring

end U22P
