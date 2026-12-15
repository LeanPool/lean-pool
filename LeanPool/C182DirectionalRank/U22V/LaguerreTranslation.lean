/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.LaguerreProjectionError
public import Mathlib.Data.Nat.Choose.Cast

/-! The shift Y in C182, Appendix B. Multiplication of the classical
generating function by exp(Y z/(1-z)) gives the finite triangular
translation matrix and its cost. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Complex Metric
open scoped BigOperators
namespace U22V.Laguerre

/-- Exponential multiplier converting the Laguerre generating function at `t` to that at `t - Y`. -/
def laguerreShiftGenerator (Y : ℝ) (z :
    ℂ) := Complex.exp ((Y:ℂ)*(z/(1-z)))

/-- Translation coefficients from the multiplier exp(Yz/(1-z)). -/
def shiftCoeff (Y : ℝ) (k : ℕ) : ℂ :=
  iteratedDeriv k (laguerreShiftGenerator Y) 0 / (k.factorial : ℂ)

private theorem gen_translation (t Y : ℝ) :
    gen (t-Y) = fun z => gen t z * laguerreShiftGenerator Y z := by
  ext z
  simp only [gen,laguerreShiftGenerator,ofReal_sub]
  rw [show -((t:ℂ)-Y)*(z/(1-z)) = -(t:ℂ)*(z/(1-z)) + Y*(z/(1-z)) by ring,
    Complex.exp_add,mul_assoc]

/-- Finite Laguerre translation identity, derived by differentiating the
generating function at zero with the factorial normalization intact. -/
theorem ordinary_translate (j : ℕ) (t Y : ℝ) :
    ordinary j (t-Y) = ∑ k ∈ Finset.range (j+1), ordinary k t * shiftCoeff Y (j-k) := by
  have hv : (1:ℂ)-(0:ℂ)≠0 := by norm_num
  have h1 : ContDiffAt ℂ j (gen t) 0 := by unfold gen; fun_prop
  have h2 : ContDiffAt ℂ j (laguerreShiftGenerator Y) 0 := by
    unfold laguerreShiftGenerator; fun_prop
  rw [ordinary,gen_translation,iteratedDeriv_fun_mul h1 h2,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Nat.cast_choose ℂ hk',ordinary,shiftCoeff]
  have hfact (m : ℕ) : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp [hfact j,hfact k,hfact (j-k)]

/-- Cauchy's estimate at radius 1/2 gives the source translation cost. -/
theorem shiftCoeff_bound (Y : ℝ) (k : ℕ) : ‖shiftCoeff Y k‖ ≤ Real.exp |Y| * 2^k := by
  have hd : DifferentiableOn ℂ (laguerreShiftGenerator Y) (closedBall
      0 (1/2)) := by
    intro z hz
    have hn : ‖z‖ ≤ 1/2 := by simpa [mem_closedBall] using hz
    have hne : 1-z ≠ 0 := by intro hh; rw [←sub_eq_zero.mp hh,norm_one] at hn; linarith
    unfold laguerreShiftGenerator
    fun_prop
  have he (z : ℂ) (hz : z ∈ sphere 0 (1/2)) : ‖laguerreShiftGenerator
      Y z‖ ≤ Real.exp |Y| := by
    have hn : ‖z‖=1/2 := by simpa [mem_sphere] using hz
    have hd0 := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,hn] at hd0
    have hf : ‖z/(1-z)‖ ≤ 1 := by
      rw [norm_div, div_le_one (by linarith),hn]; linarith
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left hf (abs_nonneg Y)
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num : (0:ℝ)<1/2)
    ((hd.mono closure_ball_subset_closedBall).diffContOnCl) he
  rw [shiftCoeff,norm_div,show ‖(k.factorial:ℂ)‖=(k.factorial:ℝ)
      by simp, div_le_iff₀ (by exact_mod_cast k.factorial_pos)]
  convert H using 1
  simp [div_eq_mul_inv]
  ring

/-- Coefficient vector of Q(t-Y), with the canonical degree n unchanged. -/
def translated {n : ℕ} (Y : ℝ) (c : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  ∑ j, if k.val ≤ j.val then c j * shiftCoeff Y (j.val-k.val) else 0

theorem packet_translated {n : ℕ} (Y t : ℝ) (c : Fin (n + 1) → ℂ) :
    packet (translated Y c) t = packet c (t-Y) := by
  have extend {j : ℕ} (hj : j≤n) :
      (∑ k : Fin (n+1), if k.val≤j then ordinary k.val t * shiftCoeff Y (j-k.val) else 0) =
      ordinary j (t-Y) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k≤j then ordinary k t * shiftCoeff Y (j-k) else
        0),ordinary_translate]
    calc
      _ = ∑ k ∈ Finset.range (j+1), if k≤j then ordinary k t*shiftCoeff Y (j-k) else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : j+1≤n+1))
        intro k _ hk
        simp only [Finset.mem_range,not_lt] at hk
        simp [show ¬ k≤j by omega]
      _ = _ := by
        apply Finset.sum_congr rfl; intro k hk
        simp [Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  unfold packet translated
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← extend (Nat.le_of_lt_succ j.isLt), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.val ≤ j.val <;> simp [h]
  ring

/-- Uniform squared Euclidean operator budget for the finite translation. -/
theorem translated_norm_sq {n : ℕ} (Y : ℝ) (c : Fin (n + 1) → ℂ) :
    (∑ k, ‖translated Y c k‖^2) ≤
      (((n:ℝ)+1)* (Real.exp |Y| *2^n))^2 * (∑ j, ‖c j‖^2) := by
  let M := Real.exp |Y| * (2:ℝ)^n
  let S := ∑ j, ‖c j‖
  let E := ∑ j, ‖c j‖^2
  have hM : 0≤M := by dsimp [M]; positivity
  have hcs : S^2 ≤ E*((n:ℝ)+1) := by
    simpa [S,E] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) (fun _ => (1:ℝ))
  have hrow (k : Fin (n+1)) : ‖translated Y c k‖ ≤ M*S := by
    apply (norm_sum_le _ _).trans
    rw [show M*S = ∑ j, M*‖c j‖ by dsimp [S]; rw [Finset.mul_sum]]
    apply Finset.sum_le_sum; intro j _
    split_ifs with h
    · rw [norm_mul,mul_comm M]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (shiftCoeff_bound _ _).trans
      dsimp [M]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ((Nat.sub_le j.val k.val).trans
            (Nat.le_of_lt_succ j.isLt)))
        (Real.exp_pos _).le
    · simpa only [norm_zero] using mul_nonneg hM (norm_nonneg (c j))
  calc
    _ ≤ ∑ _k : Fin (n+1), (M*S)^2 :=
      Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hrow k) 2)
    _ = ((n:ℝ)+1)*M^2*S^2 := by simp; ring
    _ ≤ ((n:ℝ)+1)*M^2*(E*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by dsimp [E,M]; ring

/-- Full translated, modulated one-sided projection bound in Appendix B.
The right side depends on the original coefficients before translation. -/
theorem translated_projection_error {σ K : ℝ} (hK : 1 + |σ| ≤ K) (n N : ℕ) (Y : ℝ)
    (c : Fin (n + 1) → ℂ) :
    let d := radiusStep K
    let q := (1+d)⁻¹
    (∫ t : ℝ in Ioi 0, Real.exp (-t) *
      ‖Complex.exp (-I*(σ:ℂ)*t) * packet c (t-Y) - projected σ (translated Y c) N t‖^2) ≤
      (4*K*d⁻¹^n*q^(N+1))^2 * ((n:ℝ)+1) *
        ((((n:ℝ)+1)*(Real.exp |Y| *2^n))^2 * (∑ j, ‖c j‖^2)) / (1-q^2) := by
  dsimp only
  simp_rw [← packet_translated Y _ c]
  apply (projection_error_bound hK n N (translated Y c)).trans
  have hKpos : 0<K := by linarith [abs_nonneg σ]
  have hd : 0<radiusStep K := by unfold radiusStep; positivity
  have hq : (1+radiusStep K)⁻¹<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hq0 : 0<(1+radiusStep K)⁻¹ := by positivity
  have hden : 0<1-((1+radiusStep K)⁻¹)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hq) (add_pos hq0 zero_lt_one)]
  gcongr
  exact translated_norm_sq Y c

end U22V.Laguerre
