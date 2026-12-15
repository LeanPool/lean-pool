/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Central-binomial weights and first-order diagonal cancellation in C112,
Appendix A.2. The normalized squares allow direct comparison at two indices. -/

@[expose] public section

namespace C112

noncomputable section

/-- The (c_j) of (A.3). -/
def centralWeight (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

theorem centralWeight_pos (n : ℕ) : 0 < centralWeight n := by
  unfold centralWeight
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

private theorem centralWeight_succ (n : ℕ) :
    centralWeight (n + 1) = centralWeight n * ((n : ℝ) + 1 / 2) / (n + 1) := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [centralWeight, pow_succ]
  field_simp
  nlinarith only [h]

theorem centralWeight_sq_le (n : ℕ) : ((n : ℝ) + 1) * centralWeight n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [centralWeight]
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hp : 0 ≤ centralWeight n ^ 2 := sq_nonneg _
    have hpoly : ((n : ℝ) + 2) * ((n : ℝ) + 1 / 2) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [centralWeight_succ]
    push_cast
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hn)]
    linear_combination (norm := ring_nf) (centralWeight n ^ 2) * hpoly +
      ((n : ℝ) + 1) ^ 2 * ih
    norm_num

private def q (n : ℕ) : ℝ := ((n : ℝ) + 1 / 4) * centralWeight n ^ 2
private def x (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem q_succ (n : ℕ) :
    q (n + 1) - q n = centralWeight n ^ 2 / (16 * ((n : ℝ) + 1) ^ 2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [q, centralWeight_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem q_mono : Monotone q := monotone_nat_of_le_succ fun n => by
  apply sub_nonneg.mp
  rw [q_succ]
  positivity

private theorem q_ge (n : ℕ) : 1 / 4 ≤ q n := by
  have h : q 0 = 1 / 4 := by norm_num [q, centralWeight]
  rw [← h]
  exact q_mono (Nat.zero_le n)

private theorem q_step_le (n : ℕ) : q (n + 1) - q n ≤ x n ^ 2 - x (n + 1) ^ 2 := by
  let d : ℝ := (n : ℝ) + 1
  have hd : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd0 : 0 < d := by linarith
  have hdp : 0 < d + 1 := by linarith
  have hc : d * centralWeight n ^ 2 ≤ 1 := centralWeight_sq_le n
  have h₁ : centralWeight n ^ 2 / (16 * d ^ 2) ≤ 1 / (16 * d ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination 16 * d ^ 2 * hc
  have h₂ : 1 / (16 * d ^ 3) ≤ (1 / d) ^ 2 - (1 / (d + 1)) ^ 2 := by
    simp only [div_pow, one_pow]
    have heq : 1 / d ^ 2 - 1 / (d + 1) ^ 2 = (2 * d + 1) / (d ^ 2 * (d + 1) ^ 2) := by
      field_simp
      ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hp : (d + 1) ^ 2 ≤ 16 * d * (2 * d + 1) := by nlinarith [sq_nonneg d]
    calc
      d ^ 2 * (d + 1) ^ 2 ≤ d ^ 2 * (16 * d * (2 * d + 1)) := mul_le_mul_of_nonneg_left hp
        (sq_nonneg d)
      _ = _ := by ring
  rw [q_succ]
  refine h₁.trans (h₂.trans_eq ?_)
  simp only [x, d, Nat.cast_add, Nat.cast_one]

private theorem q_ratio_le (n m : ℕ) (h : n ≤ m) :
    |q m / q n - 1| ≤ 4 * x n ^ 2 := by
  have hn : 0 < q n := by linarith [q_ge n]
  have hm' : q m - q n ≤ x n ^ 2 - x m ^ 2 := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ k h ih => linarith [q_step_le k]
  have hm : q n ≤ q m := q_mono h
  have heq : q m / q n - 1 = (q m - q n) / q n := by rw [sub_div, div_self hn.ne']
  rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hm) hn.le), div_le_iff₀ hn]
  nlinarith [sq_nonneg (x m),
    mul_nonneg (sq_nonneg (x n)) (sub_nonneg.mpr (q_ge n))]

/-- The three physical blocks are indexed as 0, 1, 2 for offsets −1, 0, 1.
The single artificial even entry in block 0 is removed by the compression. -/
def hermiteEvenWeight (s : Fin 3) (n : ℕ) : ℝ :=
  if s = 0 ∧ n = 0 then 9 / 8 else
  Real.sqrt (Real.sqrt 3) * Real.sqrt (centralWeight (3 * n + s.val - 1) / centralWeight n)

/-- The odd weight in (A.4), including the physical entry at index zero. -/
def hermiteOddWeight (s : Fin 3) (n : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt 3))⁻¹ *
    Real.sqrt ((4 * ((3 * n + s.val : ℕ) : ℝ) + 2) / (4 * (n : ℝ) + 2) *
      (centralWeight (3 * n + s.val) / centralWeight n))

/-- `hermiteWeightCorrection s` is `(1−2s)/24` in the offset convention of (A.6). -/
def hermiteWeightCorrection (s : Fin 3) : ℝ := (3 - 2 * (s.val : ℝ)) / 24

private theorem fourth_sqrt_sqrt_three : (Real.sqrt (Real.sqrt 3)) ^ 4 = 3 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]

private theorem q_eq (m n : ℕ) :
    (centralWeight m / centralWeight n) ^ 2 =
      q m / q n * (((n : ℝ) + 1 / 4) / ((m : ℝ) + 1 / 4)) := by
  have hn : centralWeight n ≠ 0 := (centralWeight_pos n).ne'
  have hm : (m : ℝ) + 1 / 4 ≠ 0 := by positivity
  have hn' : (n : ℝ) + 1 / 4 ≠ 0 := by positivity
  unfold q
  field_simp

private def halfInterval : Set ℝ := Set.Icc 0 (1 / 2)

private theorem x_mem (n : ℕ) (hn : 1 ≤ n) : x n ∈ halfInterval := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  exact ⟨by unfold x; positivity, (div_le_iff₀ hpos).mpr (by linarith)⟩

-- A normalized function with a continuous quadratic remainder.
private def Expansion (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ E : ℝ → ℝ, ContinuousOn E halfInterval ∧
    ∀ y ∈ halfInterval, f y = 1 + d * y + y ^ 2 * E y

private theorem expansion_affine (d : ℝ) : Expansion (fun y => 1 + d * y) d :=
  ⟨fun _ => 0, continuousOn_const, by simp⟩

private theorem Expansion.mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Expansion f a) (hg : Expansion g b) :
    Expansion (fun y => f y * g y) (a + b) := by
  obtain ⟨F, hcF, hF⟩ := hf
  obtain ⟨G, hcG, hG⟩ := hg
  refine ⟨fun y => F y + G y + (a + y * F y) * (b + y * G y), by fun_prop, ?_⟩
  intro y hy
  dsimp only
  rw [hF y hy, hG y hy]
  ring

private theorem Expansion.pow {f : ℝ → ℝ} {a : ℝ} (h : Expansion f a) (k : ℕ) :
    Expansion (fun y => f y ^ k) (k * a) := by
  induction k with
  | zero => simpa using expansion_affine 0
  | succ k ih =>
    convert ih.mul h using 1
    · funext y
      rw [pow_succ]
    · push_cast
      ring

private theorem Expansion.div {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Expansion f a) (hg : Expansion g b)
    (hc : ContinuousOn g halfInterval) (hgz : ∀ y ∈ halfInterval, g y ≠ 0) :
    Expansion (fun y => f y / g y) (a - b) := by
  obtain ⟨F, hcF, hF⟩ := hf
  obtain ⟨G, hcG, hG⟩ := hg
  let E : ℝ → ℝ := fun y => (F y - G y - (a - b) * (b + y * G y)) / g y
  refine ⟨E, ContinuousOn.div (by fun_prop) hc hgz, ?_⟩
  intro y hy
  dsimp [E]
  field_simp [hgz y hy]
  rw [hF y hy, hG y hy]
  ring

private theorem Expansion.bound {f : ℝ → ℝ} {a : ℝ} (hf : Expansion f a) :
    ∃ C ≥ 0, ∀ y ∈ halfInterval, |f y - (1 + a * y)| ≤ C * y ^ 2 := by
  obtain ⟨E, hE, hex⟩ := hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y hy
  rw [hex y hy, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg y)]
  exact (mul_le_mul_of_nonneg_left ((hC y hy).trans (le_max_left _ _)) (sq_nonneg y)).trans_eq
    (mul_comm _ _)

private def evenFactor (s y : ℝ) : ℝ :=
  (1 - 3 / 4 * y) / (1 + (s / 3 - 5 / 4) * y)

private def oddFactor (s y : ℝ) : ℝ :=
  (1 + (s / 3 - 5 / 6) * y) ^ 2 * (1 - 3 / 4 * y) / ((1 + (-(1 / 2)) * y) ^ 2 * (1 + (s / 3 -
    11 / 12) * y))

private theorem evenDenom_pos {s y : ℝ} (hs : 0 ≤ s) (hy : y ∈ halfInterval) :
    0 < 1 + (s / 3 - 5 / 4) * y := by
  rcases hy with ⟨h0, h1⟩
  nlinarith [mul_nonneg hs h0]

private theorem oddDenom_pos {s y : ℝ} (hs : 0 ≤ s) (hy : y ∈ halfInterval) :
    0 < (1 + (-(1 / 2)) * y) ^ 2 * (1 + (s / 3 - 11 / 12) * y) := by
  rcases hy with ⟨h0, h1⟩
  exact mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith [mul_nonneg hs h0])

private theorem evenFactor_cont (s : ℝ) (hs : 0 ≤ s) :
    ContinuousOn (evenFactor s) halfInterval := by
  unfold evenFactor
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => (evenDenom_pos hs hy).ne')

private theorem oddFactor_cont (s : ℝ) (hs : 0 ≤ s) :
    ContinuousOn (oddFactor s) halfInterval := by
  unfold oddFactor
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => (oddDenom_pos hs hy).ne')

private theorem evenFactor_expansion (s : Fin 3) :
    Expansion (evenFactor s.val) (4 * hermiteWeightCorrection s) := by
  unfold evenFactor hermiteWeightCorrection
  convert (expansion_affine (-(3 / 4))).div (expansion_affine ((s.val : ℝ) / 3 - 5 / 4))
      (by fun_prop) (fun y hy => (evenDenom_pos (Nat.cast_nonneg _) hy).ne') using 1
  · funext y
    ring
  · ring

private theorem oddFactor_expansion (s : Fin 3) :
    Expansion (oddFactor s.val) (4 * -hermiteWeightCorrection s) := by
  unfold oddFactor hermiteWeightCorrection
  convert (((expansion_affine ((s.val : ℝ) / 3 - 5 / 6)).pow 2).mul
      (expansion_affine (-(3 / 4)))).div
      (((expansion_affine (-(1 / 2))).pow 2).mul (expansion_affine ((s.val : ℝ) / 3 - 11 / 12)))
      (by fun_prop) (fun y hy => (oddDenom_pos (Nat.cast_nonneg (α := ℝ) s.val) hy).ne') using 1
  · funext y
    ring
  · ring

private theorem even_fourth (s : Fin 3) (n : ℕ) (hn : 1 ≤ n) :
    (hermiteEvenWeight s n) ^ 4 = q (3 * n + s.val - 1) / q n * evenFactor s.val (x n) := by
  have hindex : 1 ≤ 3 * n + s.val := by omega
  have hcast : ((3 * n + s.val - 1 : ℕ) : ℝ) = 3 * (n : ℝ) + s.val - 1 := by
    push_cast [Nat.cast_sub hindex]
    ring
  have hpos : 0 ≤ centralWeight (3 * n + s.val - 1) / centralWeight n :=
    div_nonneg (centralWeight_pos _).le (centralWeight_pos _).le
  have hnot : ¬(s = 0 ∧ n = 0) := by omega
  simp only [hermiteEvenWeight, hnot, ite_false, mul_pow, fourth_sqrt_sqrt_three]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hpos, q_eq]
  rw [← mul_assoc, mul_comm 3, mul_assoc]
  congr 1
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  have hm' : ((3 * n + s.val - 1 : ℕ) : ℝ) + 1 / 4 ≠ 0 := by positivity
  have hy : 1 - 3 / 4 * x n = ((n : ℝ) + 1 / 4) / ((n : ℝ) + 1) := by
    unfold x
    field_simp
    ring
  have hy' : 1 + ((s.val : ℝ) / 3 - 5 / 4) * x n =
      (((3 * n + s.val - 1 : ℕ) : ℝ) + 1 / 4) / (3 * ((n : ℝ) + 1)) := by
    rw [x, hcast]
    field_simp
    ring
  rw [evenFactor, hy, hy']
  field_simp

private theorem odd_fourth (s : Fin 3) (n : ℕ) (_hn : 1 ≤ n) :
    (hermiteOddWeight s n) ^ 4 = q (3 * n + s.val) / q n * oddFactor s.val (x n) := by
  have hpos : 0 ≤ (4 * ((3 * n + s.val : ℕ) : ℝ) + 2) / (4 * (n : ℝ) + 2) *
      (centralWeight (3 * n + s.val) / centralWeight n) := by
    exact mul_nonneg (by positivity)
      (div_nonneg (centralWeight_pos _).le (centralWeight_pos _).le)
  rw [hermiteOddWeight, mul_pow, inv_pow, fourth_sqrt_sqrt_three,
    show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hpos, mul_pow, q_eq]
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  have hm' : ((3 * n + s.val : ℕ) : ℝ) + 1 / 4 ≠ 0 := by positivity
  have hn'' : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
  have hnum : 1 + ((s.val : ℝ) / 3 - 5 / 6) * x n =
      (4 * ((3 * n + s.val : ℕ) : ℝ) + 2) / (12 * ((n : ℝ) + 1)) := by
    unfold x
    push_cast
    field_simp
    ring
  have hden₀ : 1 + (-(1 / 2)) * x n = (4 * (n : ℝ) + 2) / (4 * ((n : ℝ) + 1)) := by
    unfold x
    field_simp
    ring
  have hden₁ : 1 + ((s.val : ℝ) / 3 - 11 / 12) * x n =
      (((3 * n + s.val : ℕ) : ℝ) + 1 / 4) / (3 * ((n : ℝ) + 1)) := by
    unfold x
    push_cast
    field_simp
    ring
  have hnum₀ : 1 - 3 / 4 * x n = ((n : ℝ) + 1 / 4) / ((n : ℝ) + 1) := by
    unfold x
    field_simp
    ring
  rw [oddFactor, hnum, hnum₀, hden₀, hden₁]
  have hq : q n ≠ 0 := (by linarith [q_ge n] : 0 < q n).ne'
  field_simp
  ring

private theorem weightCorrection_bound (s : Fin 3) : |hermiteWeightCorrection s| ≤ 1 := by
  have h0 : 0 ≤ (s.val : ℝ) := Nat.cast_nonneg _
  have h2 : (s.val : ℝ) ≤ 2 := by exact_mod_cast (Nat.le_of_lt_succ s.isLt)
  unfold hermiteWeightCorrection
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem abs_sub_le_eight_fourth {u v : ℝ} (hu : 0 ≤ u) (hv : 1 / 2 ≤ v) :
    |u - v| ≤ 8 * |u ^ 4 - v ^ 4| := by
  have hv0 : 0 ≤ v := by linarith
  have hcube : (1 / 2 : ℝ) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by norm_num) hv 3
  have hsum := show (1 / 8 : ℝ) ≤ u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 by
    have : 0 ≤ u ^ 3 + u ^ 2 * v + u * v ^ 2 := by positivity
    linarith
  have heq : u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3)]
  linarith only [mul_le_mul_of_nonneg_left hsum (abs_nonneg (u - v))]

private theorem residual_from_fourth (u : ℕ → ℝ) (m : ℕ → ℕ) (F : ℝ → ℝ) (k : ℝ)
    (hk : |k| ≤ 1) (hu : ∀ n, 0 ≤ u n) (hm : ∀ n, 1 ≤ n → n ≤ m n)
    (hfourth : ∀ n, 1 ≤ n → (u n) ^ 4 = q (m n) / q n * F (x n))
    (hF : Expansion F (4 * k)) (hcF : ContinuousOn F halfInterval) :
    ∃ C ≥ 0, ∀ n, 1 ≤ n → |u n - (1 + k * x n)| ≤ C * x n ^ 2 := by
  obtain ⟨C₁, hC₁, hF₁⟩ := hF.bound
  have hex : Expansion (fun y => (1 + k * y) ^ 4) (4 * k) := by
    simpa using (expansion_affine k).pow 4
  obtain ⟨C₂, hC₂, hF₂⟩ := hex.bound
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcF
  refine ⟨8 * (4 * max B 0 + C₁ + C₂), by positivity, ?_⟩
  intro n hn
  have hy := x_mem n hn
  have hy0 := hy.1
  have hy2 := hy.2
  have hk' := (abs_le.mp hk).1
  have hv : 1 / 2 ≤ 1 + k * x n := by nlinarith [mul_nonneg (by linarith : 0 ≤ k + 1) hy0]
  have hdiff : |(u n) ^ 4 - F (x n)| ≤ 4 * max B 0 * x n ^ 2 := by
    rw [hfourth n hn, ← sub_one_mul, abs_mul]
    calc
      _ ≤ (4 * x n ^ 2) * max B 0 :=
        mul_le_mul (q_ratio_le n (m n) (hm n hn))
          ((hB _ hy).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hlinear := hF₁ _ hy
  have hpower := hF₂ _ hy
  have hbound : |(u n) ^ 4 - (1 + k * x n) ^ 4| ≤ (4 * max B 0 + C₁ + C₂) * x n ^ 2 := by
    have htriangle₁ := abs_sub_le ((u n) ^ 4) (F (x n)) ((1 + k * x n) ^ 4)
    have htriangle₂ := abs_sub_le (F (x n)) (1 + 4 * k * x n) ((1 + k * x n) ^ 4)
    rw [abs_sub_comm (1 + 4 * k * x n)] at htriangle₂
    linarith
  calc
    _ ≤ 8 * |(u n) ^ 4 - (1 + k * x n) ^ 4| := abs_sub_le_eight_fourth (hu n) hv
    _ ≤ 8 * ((4 * max B 0 + C₁ + C₂) * x n ^ 2) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

private theorem even_nonneg (s : Fin 3) (n : ℕ) : 0 ≤ hermiteEvenWeight s n := by
  unfold hermiteEvenWeight
  split <;> positivity

private theorem odd_nonneg (s : Fin 3) (n : ℕ) : 0 ≤ hermiteOddWeight s n := by
  unfold hermiteOddWeight
  positivity

/-- The even remainder in (A.6) has a quadratic inverse-index bound. -/
theorem hermiteEvenResidual_bound (s : Fin 3) :
    ∃ C ≥ 0, ∀ n, 1 ≤ n →
      |hermiteEvenWeight s n - (1 + hermiteWeightCorrection s / ((n : ℝ) + 1))| ≤
        C / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    residual_from_fourth (hermiteEvenWeight s) (fun n => 3 * n + s.val - 1)
      (evenFactor s.val) (hermiteWeightCorrection s) (weightCorrection_bound s)
      (even_nonneg s) (by omega) (even_fourth s) (evenFactor_expansion s)
      (evenFactor_cont _ (Nat.cast_nonneg _))
  refine ⟨C, hC, fun n hn => ?_⟩
  simpa only [x, div_pow, one_pow, mul_one_div] using h n hn

/-- The odd remainder in (A.6) has the opposite first-order coefficient. -/
theorem hermiteOddResidual_bound (s : Fin 3) :
    ∃ C ≥ 0, ∀ n, 1 ≤ n →
      |hermiteOddWeight s n - (1 - hermiteWeightCorrection s / ((n : ℝ) + 1))| ≤
        C / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    residual_from_fourth (hermiteOddWeight s) (fun n => 3 * n + s.val)
      (oddFactor s.val) (-hermiteWeightCorrection s) (by simpa using weightCorrection_bound s)
      (odd_nonneg s) (by omega) (odd_fourth s) (oddFactor_expansion s)
      (oddFactor_cont _ (Nat.cast_nonneg _))
  refine ⟨C, hC, fun n hn => ?_⟩
  simpa only [x, div_pow, one_pow, mul_one_div, neg_div, sub_eq_add_neg] using h n hn

private theorem summable_remainder {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, 1 ≤ n → |f n| ≤ C / ((n : ℝ) + 1) ^ 2) :
    Summable (fun n => |f n|) := by
  have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have htail : Summable (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2) := by
    simpa only [mul_one_div] using hp.mul_left C
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => h (n + 1) (by omega))
    ((summable_nat_add_iff 1).mpr htail)

/-- Both diagonal residuals in (A.6) are absolutely summable. -/
theorem hermiteResiduals_summable (s : Fin 3) :
    Summable (fun n : ℕ =>
      |hermiteEvenWeight s n - (1 + hermiteWeightCorrection s / ((n : ℝ) + 1))|) ∧
    Summable (fun n : ℕ =>
      |hermiteOddWeight s n - (1 - hermiteWeightCorrection s / ((n : ℝ) + 1))|) := by
  obtain ⟨_, _, ha⟩ := hermiteEvenResidual_bound s
  obtain ⟨_, _, hb⟩ := hermiteOddResidual_bound s
  exact ⟨summable_remainder ha, summable_remainder hb⟩

/-- The real amplitude (p_j) in (A.3), with its alternating sign. -/
def hermiteEvenAmplitude (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.sqrt (centralWeight n)

/-- The real amplitude (r_j) in (A.3). -/
def hermiteOddAmplitude (n : ℕ) : ℝ :=
  Real.sqrt (4 * (n : ℝ) + 2) * hermiteEvenAmplitude n

private theorem hermiteEvenAmplitude_sq (n : ℕ) :
    hermiteEvenAmplitude n ^ 2 = (Real.sqrt Real.pi)⁻¹ * centralWeight n := by
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  rw [hermiteEvenAmplitude, mul_pow, mul_pow, hsign, one_mul, inv_pow,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (centralWeight_pos n).le]

private theorem hermiteOddAmplitude_sq (n : ℕ) :
    hermiteOddAmplitude n ^ 2 =
      (4 * (n : ℝ) + 2) * ((Real.sqrt Real.pi)⁻¹ * centralWeight n) := by
  rw [hermiteOddAmplitude, mul_pow, Real.sq_sqrt (by positivity), hermiteEvenAmplitude_sq]

private theorem centralWeight_le_inv_sqrt (n : ℕ) :
    centralWeight n ≤ (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
  have hz : 0 < (n : ℝ) + 1 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [inv_pow, Real.sq_sqrt hz.le, ← one_div, le_div_iff₀ hz]
  simpa [mul_comm] using centralWeight_sq_le n

private theorem centralWeight_le_one (n : ℕ) : centralWeight n ≤ 1 := by
  unfold centralWeight
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.centralBinom_le_four_pow n

/-- The even sequence `α_j = p_j/(j+1)` in (A.7) is square-summable. -/
theorem hermiteAlpha_summable :
    Summable (fun n : ℕ => (hermiteEvenAmplitude n / ((n : ℝ) + 1)) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hπ : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (h.mul_left (Real.sqrt
    Real.pi)⁻¹)
  rw [div_pow, hermiteEvenAmplitude_sq, mul_one_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hπ (centralWeight_le_one n)) (sq_nonneg _)

/-- The odd sequence `β_j = r_j/(j+1)` in (A.7) is square-summable. -/
theorem hermiteBeta_summable :
    Summable (fun n : ℕ => (hermiteOddAmplitude n / ((n : ℝ) + 1)) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) ^ (3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  have hπ : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (h.mul_left (4 * (Real.sqrt Real.pi)⁻¹))
  let d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hds : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  rw [div_pow, hermiteOddAmplitude_sq]
  change (4 * (n : ℝ) + 2) * ((Real.sqrt Real.pi)⁻¹ * centralWeight n) / d ^ 2 ≤ _
  calc
    _ ≤ (4 * d) * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt d)⁻¹) / d ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg d)
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (centralWeight_le_inv_sqrt n) hπ)
        (mul_nonneg hπ (centralWeight_pos n).le) (by positivity)
      change 4 * (n : ℝ) + 2 ≤ 4 * ((n : ℝ) + 1)
      linarith
    _ = _ := by
      change 4 * d * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt d)⁻¹) / d ^ 2 =
        (4 * (Real.sqrt Real.pi)⁻¹) * (1 / (d ^ (3 / 2 : ℝ)))
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      field_simp

end

end C112

end
