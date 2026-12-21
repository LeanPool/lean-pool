/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B145.RawClosure

/-! The exact original deterministic grid resolution in S6 §Grid, rather
than the smaller epsilon-to-the-sixth grid used in the continuous proof. -/

@[expose] public section
namespace U12B150
open Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Path A62U12.Family
  U12B136 U12B139 U12B143 U12B145
open scoped ENNReal NNReal
noncomputable section


/-- Scale converting movie accuracy into a mesh-size constraint, including padding and horizon. -/
def gridScale (W T : ℝ) : ℝ :=
  (32+84*W+8/(W-T))*(1+2*Real.sqrt T)

theorem gridScale_majorizes {W T : ℝ} (T0 : 0 ≤ T) (slack : T < W) :
    errorConstant W T*(1+2*Real.sqrt T)≤gridScale W T := by
  have w0 : 0≤W := T0.trans slack.le
  have g0 : 0<W-T := sub_pos.mpr slack
  unfold gridScale errorConstant
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_eq_mul_inv]
  linarith only [w0,inv_pos.mpr g0]

theorem gridScale_pos {W T : ℝ} (T0 : 0 ≤ T) (slack : T < W) : 0<gridScale W T :=
  (mul_pos (errorConstant_pos T0 slack) (by positivity)).trans_le (gridScale_majorizes T0 slack)

/-- Choose the mesh step as the square of tolerance divided by the grid scale. -/
def quadraticStep (W T ε : ℝ) : ℝ := (ε/gridScale W T)^2

theorem quadratic_step_formula {W T ε : ℝ} :
    quadraticStep W T ε=(1/(gridScale W T)^2)*ε^2 := by
  unfold quadraticStep
  rw [div_pow,div_eq_mul_inv,one_div,mul_comm]

theorem quadratic_budget {W L R u ε : ℝ} (T0 : 0 < L + R) (slack : L + R < W) (u0 : 0 < u) (ε0 :
    0 < ε)
    (small : ε ≤ gridScale W (L + R) * Real.sqrt (min 1 u)) :
    let h := quadraticStep W (L+R) ε
    0<h ∧ h≤min 1 u ∧
      errorBudget h L R W ((L+R)/h).toNNReal≤ENNReal.ofReal ε ∧
      poissonMeasure ((L+R)/h).toNNReal (Ioi ⌊W/h⌋₊)≤ENNReal.ofReal ε := by
  let T := L+R
  let K := gridScale W T
  let h := quadraticStep W T ε
  have K0 : 0<K := gridScale_pos T0.le slack
  have r0 : 0<ε/K := div_pos ε0 K0
  have hh : 0<h := sq_pos_of_pos r0
  have r : ε/K≤Real.sqrt (min 1 u) := (div_le_iff₀ K0).mpr (by simpa only [mul_comm] using small)
  have b : h≤min 1 u := by
    have m := mul_le_mul r r r0.le (Real.sqrt_nonneg (min 1 u))
    rw [←pow_two,←pow_two,Real.sq_sqrt (le_min zero_le_one u0.le)] at m
    exact m
  have h1 : h≤1 := b.trans (min_le_left _ _)
  have hs : Real.sqrt h=ε/K := Real.sqrt_sq r0.le
  have le : h≤Real.sqrt h := by
    have le1 : Real.sqrt h≤1 := by simpa using Real.sqrt_le_sqrt h1
    have mm := mul_nonneg (Real.sqrt_nonneg h) (sub_nonneg.mpr le1)
    nlinarith only [mm,Real.sq_sqrt hh.le]
  have B : errorConstant W T*(h+2*Real.sqrt (T*h))≤ε := by
    rw [Real.sqrt_mul T0.le]
    calc
      _≤errorConstant W T*(Real.sqrt h+2*(Real.sqrt T*Real.sqrt h)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left le _) (errorConstant_pos T0.le slack).le
      _=(errorConstant W T*(1+2*Real.sqrt T))*Real.sqrt h := by ring
      _≤K*Real.sqrt h := mul_le_mul_of_nonneg_right (gridScale_majorizes T0.le
        slack) (Real.sqrt_nonneg _)
      _=ε := by rw [hs];field_simp
  have er := (exact_budget hh T0 slack).trans (ENNReal.ofReal_le_ofReal B)
  exact ⟨hh,b,er,(exact_overflow_le_budget hh T0.le).trans er⟩

theorem quadratic_ge_sixth {W T ε : ℝ} (T0 : 0 ≤ T) (slack : T < W) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (small : ε ≤ 1 / gridScale W T) : ε^6≤quadraticStep W T ε := by
  let K := gridScale W T
  have K0 : 0<K := gridScale_pos T0 slack
  have p : ε^2≤ε := by rw [pow_two];exact mul_le_of_le_one_right ε0.le ε1
  have q : ε^2*K≤1 := (le_div_iff₀ K0).mp (p.trans small)
  have v : ε^3≤ε/K := (le_div_iff₀ K0).mpr (by
    have z := mul_le_mul_of_nonneg_left q ε0.le
    convert z using 1 <;> ring)
  have e := mul_le_mul v v (by positivity : 0≤ε^3) (by positivity : 0≤ε/K)
  change ε^6≤(ε/K)^2
  nlinarith only [e]

theorem quadratic_log_absorb {W T u a ε : ℝ} (T0 : 0 ≤ T) (slack : T < W)
    (u0 : 0 < u) (a0 : 0 < a) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (small : ε ≤ 1 / gridScale W T) (tiny : ε ≤ (a / (2 * entropyLoss u)) ^ 2) :
    (2/u)*(1+Real.log (1/quadraticStep W T ε))+3≤(a/2)/ε := by
  have h := quadratic_ge_sixth T0 slack ε0 ε1 small
  have h0 : 0<ε^6 := pow_pos ε0 _
  have logs := Real.log_le_log (one_div_pos.mpr (h0.trans_le h)) (one_div_le_one_div_of_le h0 h)
  have loss := (sixth_grid_loss u0 ε0 ε1).trans
    (log_loss_absorb (by unfold entropyLoss;positivity) a0 ε0 tiny)
  have z := mul_le_mul_of_nonneg_left (add_le_add_right logs 1) (by positivity : 0≤2/u)
  linarith only [loss,z]

end
end U12B150
