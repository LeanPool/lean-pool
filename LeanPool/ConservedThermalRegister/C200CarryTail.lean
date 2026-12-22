/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200TableCert
public import LeanPool.ConservedThermalRegister.EnergyShell

/-! # One signed unbounded carry exception over the full coding experiment -/

@[expose] public section

namespace C200.Coding
open C200.Entropy.Pulse C200.Physical Finset Real U3
open scoped ENNReal
noncomputable section

/-- One raw absolute mass controls every true read and every block. -/
def rawTotal {R n : ℕ} (x : Fin n → Fin R → ℤ) : ℝ :=
  ∑ i, ∑ j, |(x i j : ℝ)|

/-- Absolute exponential moments are finite even for the original unbounded
Gaussian digits, including both signs. -/
theorem abs_tilt_bound (u : ℝ) {T : ℝ} (hT : 0 < T) :
    (∑' z : ℤ, thermalSite u T z * ee |(z : ℝ)|) ≤ partitionRatio u T * ee (|u| + T) :=
  by
  let C := partitionRatio u T * ee (|u| + T)
  have site (z : ℤ) : thermalSite u T z * ee |(z : ℝ)| ≤ C * thermalSite u (2 * T) z :=
    by
    rw [site_tilt u hT]
    change _ ≤ (partitionRatio u T * ee (|u| + T)) * _
    rw [mul_right_comm _ (thermalSite u (2 * T) z) _, mul_assoc (partitionRatio u T) _ _, ←
      ee_add]
    apply mul_le_mul_left; apply mul_le_mul_right; apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have sq : |(z : ℝ) - u| ≤ ((z : ℝ) - u) ^ 2 / (4 * T) + T :=
      by
      rw [abs_le]; constructor
      · rw [neg_le, ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * T)]
        nlinarith [sq_nonneg ((z : ℝ) - u + 2 * T)]
      · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * T)]
        nlinarith [sq_nonneg ((z : ℝ) - u - 2 * T)]
    have tri : |(z : ℝ)| ≤ |(z : ℝ) - u| + |u| := by simpa using abs_add_le ((z : ℝ) - u) u
    rw [neg_div]; linarith
  calc
    _ ≤ ∑' z, C * thermalSite u (2 * T) z := tsum_le_tsum site
    _ = _ := by
      rw [ENNReal.tsum_mul_left, thermalSite_norm u (by linarith : 0 < 2 * T), mul_one]

/-- Full heterogeneous product has a factored exponential moment. -/
theorem abs_grid_moment {R : ℕ} (u T : Fin R → ℝ) (n : ℕ) :
    (∑' x : Fin n → Fin R → ℤ, thermalGrid R n u T x * ee (rawTotal x)) =
      (∏ j, ∑' z : ℤ, thermalSite (u j) (T j) z * ee |(z : ℝ)|) ^ n :=
  by
  rw [← rawProduct_mass R n (fun j (z : ℤ) => thermalSite (u j) (T j) z * ee |(z : ℝ)|)]
  apply tsum_congr; intro x
  unfold thermalGrid rawTotal rawProduct
  rw [ee_sum]; simp_rw [ee_sum]; rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _; exact (prod_mul_distrib).symm

/-- A single large deviation, not one estimate charged independently for each
message and boundary: outside mass exp(-n), raw absolute cost is ≤B*n. -/
theorem raw_exp_tail {R : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) :
    ∃ B : ℝ,0<B ∧ ∀ n : ℕ,
      (∑' x : Fin n→Fin R→ℤ,if B*n≤rawTotal x then thermalGrid R n u T x else 0) ≤ ee (-(n:ℝ)) := by
  let M := ∏ j,partitionRatio (u j) (T j)*ee (|u j|+T j)
  have Mf : M ≠ ∞ :=
    ENNReal.prod_ne_top (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  let C := max M.toReal 1
  have cp : 0<C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have c1 : 1≤C := le_max_right _ _
  let B := 1+Real.log C
  refine ⟨B,by have := Real.log_nonneg c1;dsimp [B];linarith,?_⟩
  intro n
  let q := thermalGrid R n u T
  let t := ee (-(B*n))
  have pt (x : Fin n→Fin R→ℤ) : (if B*n≤rawTotal x then q x else 0)≤t*(q x*ee (rawTotal x)) := by
    split
    · rename_i h
      rw [mul_left_comm]
      calc q x = q x*1 := (mul_one _).symm
           _ ≤ q x*(t*ee (rawTotal x)) := by
             apply mul_le_mul_right
             change _ ≤ ee (-(B*n))*ee (rawTotal x)
             rw [←ee_add];change _≤ENNReal.ofReal _
             rw [←ENNReal.ofReal_one];apply ENNReal.ofReal_le_ofReal
             exact Real.one_le_exp (by linarith)
    · exact zero_le
  have m := Finset.prod_le_prod (s:=univ) (fun j _=>abs_tilt_bound (u j) (hT j))
  have hM : M≤ee (Real.log C) := by
    change _ ≤ ENNReal.ofReal (Real.exp (Real.log C));rw [Real.exp_log cp]
    rw [←ENNReal.ofReal_toReal Mf];apply ENNReal.ofReal_le_ofReal
    exact le_max_left _ _
  calc _ ≤ ∑' x,t*(q x*ee (rawTotal x)) := tsum_le_tsum pt
       _ = t * (∏ j, ∑' z : ℤ, thermalSite (u j) (T j) z * ee |(z : ℝ)|) ^ n := by
         rw [ENNReal.tsum_mul_left, abs_grid_moment]
       _ ≤ t*(ee (Real.log C))^n := mul_le_mul_right (pow_le_pow_left (m.trans hM) n) _
       _ = _ := by
         have powexp : ee ((n:ℝ)*Real.log C)=ee (Real.log C)^n := by
           simp [ee,Real.exp_natCast_mul,ENNReal.ofReal_pow (Real.exp_pos _).le]
         rw [←powexp,←ee_add];congr 1;dsimp [B];ring

/-- A command and shared blank read at any selected coordinate positions. -/
def commandDigits {R n m : ℕ} (e : Fin m ↪ Fin n) (cmd : Fin n → Bool) (l r : Fin R)
    (x : Fin n → Fin R → ℤ) (i : Fin m) :=
  bit (cmd (e i)) + x (e i) l - x (e i) r

/-- Uniform over all subwords, commands and choices of blank and reported row. -/
theorem all_boundary_bound {R n m : ℕ} (e : Fin m ↪ Fin n) (cmd : Fin n → Bool) (l r : Fin R)
    (x : Fin n → Fin R → ℤ) :
    let c := (normalize m (commandDigits e cmd l r x) (0, 0)).2
    |(c.1 : ℝ)| + |(c.2 : ℝ)| ≤ 8 * rawTotal x + 8 * n :=
  by
  let row := fun i : Fin n => ∑ j, |(x i j : ℝ)|
  have one (i : Fin m) : |(commandDigits e cmd l r x i : ℝ)| + 1 ≤ 2 * (row (e i) + 1) :=
    by
    have left : |(x (e i) l : ℝ)| ≤ row (e i) :=
      single_le_sum (fun j _ => abs_nonneg (x (e i) j : ℝ)) (mem_univ l)
    have right : |(x (e i) r : ℝ)| ≤ row (e i) :=
      single_le_sum (fun j _ => abs_nonneg (x (e i) j : ℝ)) (mem_univ r)
    have b : |(bit (cmd (e i)) : ℝ)| ≤ 1 := by cases h : cmd (e i) <;> norm_num [bit]
    dsimp only [commandDigits]; push_cast
    linarith [abs_sub ((bit (cmd (e i)) : ℝ) + (x (e i) l : ℝ)) (x (e i) r : ℝ),
      abs_add_le (bit (cmd (e i)) : ℝ) (x (e i) l : ℝ)]
  have sub : (∑ i : Fin m, (row (e i) + 1)) ≤ ∑ i : Fin n, (row i + 1) :=
    by
    rw [← sum_map (s := univ) e (fun i => row i + 1)]
    apply sum_le_univ_sum_of_nonneg; intro i;
    exact add_nonneg (sum_nonneg (fun j _ => abs_nonneg _)) zero_le_one
  have total := sum_le_sum (s := univ) (fun i _ => one i)
  rw [← mul_sum] at total
  have bound := terminal_l1 m (commandDigits e cmd l r x)
  change _ ≤ 8 * (∑ i, row i) + 8 * n
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at sub total bound
  linarith

open Classical in
/-- A polynomial carry box n² covers every original carry except on one set of
probability ≤ exp(-n), uniformly over message choice and all block boundaries. -/
theorem true_carry_cube {R : ℕ} (u T : Fin R → ℝ) (hT : ∀ j, 0 < T j) :
    ∃ n₀ : ℕ,
      ∀ n ≥ n₀,
        (∑' x : Fin n → Fin R → ℤ,
            if
                (∃ (m : ℕ) (e : Fin m ↪ Fin n) (cmd : Fin n → Bool) (l r : Fin R),
                  let c := (normalize m (commandDigits e cmd l r x) (0, 0)).2
                  (n : ℝ) ^ 2 < |(c.1 : ℝ)| ∨ (n : ℝ) ^ 2 < |(c.2 : ℝ)|) then
              thermalGrid R n u T x
            else 0) ≤
          ee (-(n : ℝ)) :=
  by
  classical
  obtain ⟨B, _, tail⟩ := raw_exp_tail u T hT
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * B + 8)
  refine ⟨N, ?_⟩; intro n hn
  apply le_trans _ (tail n)
  apply tsum_le_tsum; intro x
  by_cases z : B * n ≤ rawTotal x
  · simp only [z, ↓reduceIte]; split <;> simp
  · have no (m : ℕ) (e : Fin m ↪ Fin n) (cmd : Fin n → Bool) (l r : Fin R) :
      let c := (normalize m (commandDigits e cmd l r x) (0, 0)).2
      ¬((n : ℝ) ^ 2 < |(c.1 : ℝ)| ∨ (n : ℝ) ^ 2 < |(c.2 : ℝ)|) :=
      by
      have nr : 8 * B + 8 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      have top := mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have bd := all_boundary_bound e cmd l r x
      dsimp only at bd ⊢
      push Not at z
      push Not
      constructor <;>
        nlinarith [abs_nonneg (((normalize m (commandDigits e cmd l r x) (0, 0)).2.1) : ℝ),
          abs_nonneg (((normalize m (commandDigits e cmd l r x) (0, 0)).2.2) : ℝ)]
    have none :
      ¬(∃ (m : ℕ) (e : Fin m ↪ Fin n) (cmd : Fin n → Bool) (l r : Fin R),
          let c := (normalize m (commandDigits e cmd l r x) (0, 0)).2
          (n : ℝ) ^ 2 < |(c.1 : ℝ)| ∨ (n : ℝ) ^ 2 < |(c.2 : ℝ)|) :=
      by rintro ⟨m, e, cmd, l, r, h⟩; exact no m e cmd l r h
    simp [none, z]

end
end C200.Coding
