/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZCLastLevel
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ7ConcreteLift

/-! Summation at the S6 scales. The result bounds actual one-coordinate
wrong-stop probabilities, not presumed error constants per level. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open Real
open A62U12.Physical
/-- Tolerance for level `i` as a function of its distance from final depth `J`. -/
def width (J i : ℕ) := d i*sqrt ((2:ℝ)^J/(2:ℝ)^i)
private theorem power_width (i k : ℕ) :
    width (k+i) i = d i*(sqrt 2)^k := by
  have eq : (2:ℝ)^(k+i)/(2:ℝ)^i=(2:ℝ)^k := by rw [pow_add]; field_simp
  rw [width,eq]
  congr 1
  clear eq
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,sqrt_mul (by positivity),ih,pow_succ]

theorem width_loss (J i : ℕ) (hi : i ≤ J) :
    1/(((4:ℝ)^i)^2*(width J i)^3) ≤ d J*(3/4:ℝ)^(J-i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left,show i+k=k+i by omega,power_width,d_add]
  have s : (sqrt 2)^2=(2:ℝ) := sq_sqrt (by norm_num)
  have p : 0<sqrt 2 := sqrt_pos.mpr (by norm_num)
  have r : 1/(sqrt 2) ≤ (3/4:ℝ) := by
    apply (div_le_iff₀ p).mpr
    by_contra! h
    nlinarith only [s,mul_pos (by linarith : 0<4/3-sqrt 2) (by linarith : 0<4/3+sqrt 2)]
  calc
    _ = (d k*d i)*(1/(sqrt 2))^k := by
      unfold d
      rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
      have e : (sqrt 2)^k*(sqrt 2)^k=(2:ℝ)^k := by rw [←mul_pow,←sq,s]
      simp only [one_div,inv_pow]
      rw [←e]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) r _) (mul_nonneg (d_pos _).le (d_pos _).le)

private theorem geo (J : ℕ) : ∑ i ∈ Finset.range J, (3/4:ℝ)^(J-i) ≤ 3 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have re := Finset.sum_congr (s₁:=Finset.range J) rfl (fun i hi =>
      show (3/4:ℝ)^(J+1-i)=(3/4)^ (J-i)*(3/4) by
        rw [show J+1-i=J-i+1 by have := Finset.mem_range.mp hi; omega,pow_succ])
    rw [re,←Finset.sum_mul,show J+1-J=1 by omega,pow_one]
    linarith
/-- Sum of crossing errors over levels, with zero margin at the final level. -/
def layers (B J : ℕ) (z : ℝ) :=
  (∑ i ∈ Finset.range J, error (B*4^i) (4^i) z (width J i))+
  error (B*4^J) (4^J) z 0

theorem early_layers {B : ℕ} (hb : 0 < B) (J : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range J, error (B*4^i) (4^i) z (width J i)) ≤
       450*d J+(J:ℝ)*9/B := by
  have e (i : ℕ) (hi : i<J) :
      error (B*4^i) (4^i) z (width J i) ≤ 150*d J*(3/4:ℝ)^(J-i)+9/B := by
    have hw : 0<width J i := mul_pos (d_pos _) (sqrt_pos.mpr (by positivity))
    have b := early_error (B*4^i) (4^i) z hw (by positivity) (by positivity)
    push_cast at b
    have w := mul_le_mul_of_nonneg_left (width_loss J i hi.le) (show (0:ℝ)≤150 by norm_num)
    have c : 9*(4:ℝ)^i/((B:ℝ)*4^i)=9/(B:ℝ) := by field_simp
    rw [c] at b
    calc
      _ ≤ _ := b
      _ = 150*(1/(((4:ℝ)^i)^2*width J i^3))+9/B := by ring
      _ ≤ 150*(d J*(3/4:ℝ)^(J-i))+9/B := add_le_add w le_rfl
      _ = _ := by ring
  have sm := Finset.sum_le_sum (s:=Finset.range J) (fun i h => e i (Finset.mem_range.mp h))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at sm
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sm
  have g := mul_le_mul_of_nonneg_left (geo J) (mul_nonneg (by norm_num : (0:ℝ)≤150) (d_pos J).le)
  calc
    _ ≤ _ := sm
    _ ≤ _ := add_le_add g (le_refl ((J:ℝ)*(9/B)))
    _ = _ := by ring
theorem layer_accuracy {B : ℕ} (hb : 0 < B) (J : ℕ) (z : ℝ) :
    layers B J z ≤ 2852*d J+((J:ℝ)+1)*9/B := by
  have f := last_error (B*4^J) (4^J) z (d_pos J) (by positivity) (by positivity)
  push_cast at f
  have e : 2400/(((4:ℝ)^J)^2*d J^3)=2400*d J := by
    unfold d; rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; simp only [one_div,inv_pow]; field_simp
  have c : 9*(4:ℝ)^J/((B:ℝ)*4^J)=9/(B:ℝ) := by field_simp
  rw [e,c] at f
  unfold layers
  calc
    _ ≤ _ := add_le_add (early_layers hb J z) f
    _ = _ := by ring

theorem schedule_accuracy {B : ℕ} (J : ℕ) (hB : 2 ^ (4 * J) ≤ B) (z : ℝ) :
    layers B J z ≤ 2861*d J := by
  have hb : 0<B := lt_of_lt_of_le (by positivity) hB
  have h1 : J+1 ≤ 2^J := by
    clear hb hB
    induction J with | zero => norm_num | succ j ih => rw [pow_succ]; omega
  have h2 : J+J ≤ 4*J := by omega
  have h3 : 2^(J+J) ≤ B := (Nat.pow_le_pow_right (by decide) h2).trans hB
  rw [pow_add] at h3
  have h4 : ((J:ℝ)+1)*(2:ℝ)^J ≤ (B:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (2^J) h1).trans h3
  have h5 : ((J:ℝ)+1)*9/B ≤ 9*d J := by
    unfold d; simp only [one_div,inv_pow,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; linarith only [h4]
  linarith only [h5,layer_accuracy hb J z]
end A62U12.Accuracy
