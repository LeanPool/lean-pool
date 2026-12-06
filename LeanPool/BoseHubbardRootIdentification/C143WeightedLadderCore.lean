/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143UncappedLadderCore

/-!
Actual number-weighted ladder estimates on the uncapped finite-support core.
These statements precede completion, closed domains and propagator arguments.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AbPhLean.C143UncappedLadderCore
universe u
variable {V : Type u} [Fintype V]

/-- Lower an occupation, with truncated subtraction at zero. -/
def lower (i : Option V) (n : Occupation V) : Occupation V := n - Finsupp.single i 1

omit [Fintype V] in
@[simp] lemma lower_raise (i : Option V) (n : Occupation V) :
    lower i (n + Finsupp.single i 1) = n := by
  ext j
  by_cases h : j = i
  · subst j
    simp [lower]
  · simp [lower]

omit [Fintype V] in
/-- Exact weighted creation identity, for arbitrary real diagonal observation. -/
theorem qform_creation (w : Occupation V → ℝ) (i : Option V) (ψ : Core V) :
    qform w (creation i ψ) =
      ψ.sum (fun n z => w (n + Finsupp.single i 1) * ((n i : ℝ) + 1) * Complex.normSq z) := by
  unfold creation
  rw [qform_emb, qform_diag]
  apply Finsupp.sum_congr
  intro n hn
  simp only [raiseEmb_apply]
  rw [normSq_sqrt_nonneg _ (by positivity)]

omit [Fintype V] in
/-- Exact weighted annihilation identity, including the zero incoming occupation. -/
theorem qform_annihilation (w : Occupation V → ℝ) (i : Option V) (ψ : Core V) :
    qform w (annihilation i ψ) =
      ψ.sum (fun n z => w (lower i n) * (n i : ℝ) * Complex.normSq z) := by
  have h := congrArg (qform (V := V) (fun n => w (lower i n))) (annihilation_emb i ψ)
  rw [qform_emb, qform_diag] at h
  simpa only [raiseEmb_apply, lower_raise, normSq_sqrt_nat] using h

lemma W_raise (i : Option V) (n : Occupation V) :
    W (n + Finsupp.single i 1) = W n + 1 := by
  simp [W, total_raise, Nat.cast_add, Nat.cast_one]

lemma W_one_le (n : Occupation V) : 1 ≤ W n := by
  unfold W
  have h := Nat.cast_nonneg (α := ℝ) (total n)
  linarith

lemma W_lower_le (i : Option V) (n : Occupation V) : W (lower i n) ≤ W n := by
  have h : total (lower i n) ≤ total n := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.sub_le (n j) ((Finsupp.single i 1) j)
  have hreal : (total (lower i n) : ℝ) ≤ (total n : ℝ) := by exact_mod_cast h
  dsimp [W]
  linarith

/-- All nonnegative integral number weights; no fixed particle cap. -/
def weightPower (s : ℕ) (ψ : Core V) : Core V := diag (fun n => ((W n)^s : ℝ)) ψ

lemma sqNorm_weightPower (s : ℕ) (ψ : Core V) :
    sqNorm (weightPower s ψ) = qform (fun n => W n ^ (2*s)) ψ := by
  unfold sqNorm weightPower
  rw [qform_diag]
  apply Finsupp.sum_congr
  intro n hn
  simp only [one_mul, Complex.normSq_ofReal]
  rw [← pow_two, ← pow_mul]
  congr 2
  omega

/-- The sharp half-weight loss for annihilation, in quadratic form. -/
theorem weighted_annihilation_sq (s : ℕ) (i : Option V) (ψ : Core V) :
    sqNorm (weightPower s (annihilation i ψ)) ≤ qform (fun n => W n ^ (2*s+1)) ψ := by
  rw [sqNorm_weightPower, qform_annihilation]
  apply Finset.sum_le_sum
  intro n hn
  have hp : W (lower i n) ^ (2*s) ≤ W n ^ (2*s) :=
    pow_le_pow_left₀ (W_pos _).le (W_lower_le i n) _
  have hc : (n i : ℝ) ≤ W n := by
    have h : (n i : ℝ) ≤ (total n : ℝ) := by exact_mod_cast coord_le_total i n
    dsimp [W]
    linarith
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  calc
    W (lower i n) ^ (2*s) * (n i : ℝ) ≤ W n ^ (2*s) * W n :=
      mul_le_mul hp hc (by positivity) (pow_nonneg (W_pos n).le _)
    _ = W n ^ (2*s+1) := (pow_succ _ _).symm

/-- The finite-core weighted creation estimate used for A:E_(s+2) -> E_s. -/
theorem weighted_creation_sq (s : ℕ) (i : Option V) (ψ : Core V) :
    sqNorm (weightPower s (creation i ψ)) ≤
      (2:ℝ)^(2*s) * qform (fun n => W n ^ (2*s+1)) ψ := by
  rw [sqNorm_weightPower, qform_creation]
  simp only [qform, Finsupp.sum]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hw : W (n + Finsupp.single i 1) ≤ 2 * W n := by
    rw [W_raise]
    linarith [W_one_le n]
  have hp := pow_le_pow_left₀ (W_pos _).le hw (2*s)
  have hc : (n i : ℝ) + 1 ≤ W n := by
    have h : (n i : ℝ) ≤ (total n : ℝ) := by exact_mod_cast coord_le_total i n
    dsimp [W]
    linarith
  calc
    W (n + Finsupp.single i 1) ^ (2*s) * ((n i : ℝ) + 1) * Complex.normSq (ψ n)
        ≤ ((2 * W n) ^ (2*s) * W n) * Complex.normSq (ψ n) := by
      apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
      exact mul_le_mul hp hc (by positivity) (pow_nonneg (mul_nonneg (by norm_num) (W_pos n).le) _)
    _ = (2:ℝ)^(2*s) * (W n ^ (2*s+1) * Complex.normSq (ψ n)) := by
      rw [mul_pow, pow_succ]
      ring

/-- Integer-domain version: the creator loses at most one full number weight. -/
theorem weighted_creation_integer_sq (s : ℕ) (i : Option V) (ψ : Core V) :
    sqNorm (weightPower s (creation i ψ)) ≤
      (2:ℝ)^(2*s) * sqNorm (weightPower (s+1) ψ) := by
  refine (weighted_creation_sq s i ψ).trans ?_
  rw [sqNorm_weightPower]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply qform_mono _ ψ
  intro n
  apply pow_le_pow_right₀ (W_one_le n)
  omega

/-- Integer-domain version of the annihilation regularity estimate. -/
theorem weighted_annihilation_integer_sq (s : ℕ) (i : Option V) (ψ : Core V) :
    sqNorm (weightPower s (annihilation i ψ)) ≤ sqNorm (weightPower (s+1) ψ) := by
  refine (weighted_annihilation_sq s i ψ).trans ?_
  rw [sqNorm_weightPower]
  apply qform_mono _ ψ
  intro n
  apply pow_le_pow_right₀ (W_one_le n)
  omega

end AbPhLean.C143UncappedLadderCore
