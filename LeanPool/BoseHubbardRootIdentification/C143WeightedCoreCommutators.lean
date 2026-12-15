/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143WeightedLadderCore
public import Mathlib.Algebra.Order.Ring.Abs

/-!
Bounded number-weighted commutators of the literal uncapped ladder actions.
The bounds hold on all finite-support occupation amplitudes, uniformly over
particle number. No boundedness, closure or propagator hypothesis is assumed.
-/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AbPhLean.C143UncappedLadderCore
universe u
variable {V : Type u} [Fintype V]

/-- W^(-s), well-defined since W >= 1. -/
def invWeightPower (s : ℕ) (ψ : Core V) : Core V :=
  diag (fun n => (((W n)^s)⁻¹ : ℝ)) ψ

lemma weightPower_invWeightPower (s : ℕ) (ψ : Core V) :
    weightPower s (invWeightPower s ψ) = ψ := by
  ext n
  simp [weightPower, invWeightPower, W_pos n |>.ne']

/-- The literal normalized commutator [W^s,c_i] W^(-s). -/
def creationComm (s : ℕ) (i : Option V) (ψ : Core V) : Core V :=
  weightPower s (creation i (invWeightPower s ψ)) -
    creation i (weightPower s (invWeightPower s ψ))

/-- The literal normalized commutator [W^s,a_i] W^(-s). -/
def annihilationComm (s : ℕ) (i : Option V) (ψ : Core V) : Core V :=
  weightPower s (annihilation i (invWeightPower s ψ)) -
    annihilation i (weightPower s (invWeightPower s ψ))

lemma creationComm_coeff (s : ℕ) (i : Option V) (ψ : Core V) :
    creationComm s i ψ =
      (diag (fun n => ((Real.sqrt ((n i : ℝ)+1) *
        (((W n + 1)/W n)^s - 1) : ℝ) : ℂ)) ψ).embDomain (raiseEmb i) := by
  unfold creationComm
  rw [weightPower_invWeightPower]
  ext n
  by_cases hn : n ∈ Set.range (raiseEmb i)
  · obtain ⟨m, rfl⟩ := hn
    rw [Finsupp.embDomain_apply_self]
    simp only [Finsupp.sub_apply, weightPower, diag_apply, raiseEmb_apply,
      creation_raise, invWeightPower, W_raise]
    simp only [div_pow]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  · have hz (φ : Core V) : creation i φ n = 0 :=
      Finsupp.embDomain_of_notMem_range _ _ _ hn
    simp [weightPower, hz,
      Finsupp.embDomain_of_notMem_range _ _ _ hn]

lemma annihilationComm_coeff (s : ℕ) (i : Option V) (ψ : Core V) :
    annihilationComm s i ψ = annihilation i
      (diag (fun n => ((((W (lower i n))/W n)^s - 1 : ℝ) : ℂ)) ψ) := by
  unfold annihilationComm
  rw [weightPower_invWeightPower]
  ext n
  simp only [Finsupp.sub_apply,
    weightPower, diag_apply, annihilation_apply, invWeightPower, lower_raise, W_raise]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- Elementary scalar step used below; its arguments are actual occupation data. -/
lemma root_sqrt_le_W (i : Option V) (n : Occupation V) :
    Real.sqrt ((n i : ℝ)+1) ≤ W n := by
  have hc : (n i : ℝ)+1 ≤ W n := by
    have h : (n i : ℝ) ≤ (total n : ℝ) := by exact_mod_cast coord_le_total i n
    dsimp [W]
    linarith
  apply (Real.sqrt_le_left (W_pos n).le).mpr
  nlinarith [W_one_le n]

lemma sqrt_coord_le_W (i : Option V) (n : Occupation V) :
    Real.sqrt (n i : ℝ) ≤ W n :=
  (Real.sqrt_le_sqrt (by linarith : (n i : ℝ) ≤ (n i : ℝ)+1)).trans
    (root_sqrt_le_W i n)

/-- Creation entry bound from DRE12 (2.2), uniform in all occupation numbers. -/
theorem creation_entry_bound (s : ℕ) (i : Option V) (n : Occupation V) :
    |Real.sqrt ((n i : ℝ)+1) * (((W n+1)/W n)^s - 1)| ≤
      (s:ℝ) * 2^(s-1) := by
  have hw := W_pos n
  have hw1 := W_one_le n
  have hr0 : 0 ≤ (W n+1)/W n := by positivity
  have hr1 : 1 ≤ (W n+1)/W n := (le_div_iff₀ hw).mpr (by linarith)
  have hr2 : (W n+1)/W n ≤ 2 := (div_le_iff₀ hw).mpr (by linarith)
  have he := abs_pow_sub_pow_le (a := (W n+1)/W n) (b := (1:ℝ)) (n := s)
  simp only [one_pow, abs_of_nonneg hr0, abs_one, max_eq_left hr1] at he
  have hd : |(W n+1)/W n - 1| = (W n)⁻¹ := by
    rw [abs_of_nonneg (by linarith : 0 ≤ (W n+1)/W n-1)]
    field_simp
    ring
  rw [hd] at he
  have hp : ((W n+1)/W n)^(s-1) ≤ (2:ℝ)^(s-1) :=
    pow_le_pow_left₀ hr0 hr2 _
  calc
    |Real.sqrt ((n i : ℝ)+1) * (((W n+1)/W n)^s - 1)|
        = Real.sqrt ((n i : ℝ)+1) * |((W n+1)/W n)^s-1| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ W n * ((W n)⁻¹ * (s:ℝ) * 2^(s-1)) := by
      apply mul_le_mul (root_sqrt_le_W i n) _ (abs_nonneg _) hw.le
      exact he.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = (s:ℝ)*2^(s-1) := by
      field_simp

/-- Annihilation entry bound from DRE12 (2.1), uniform in all occupations. -/
theorem annihilation_entry_bound (s : ℕ) (i : Option V) (n : Occupation V) :
    |Real.sqrt (n i : ℝ) * (((W (lower i n))/W n)^s - 1)| ≤ (s:ℝ) := by
  by_cases hn : n i = 0
  · simp [hn]
  have ht : total (lower i n) + 1 = total n := by
    have hc : lower i n + Finsupp.single i 1 = n :=
      Finsupp.sub_add_single_one_cancel hn
    have h := total_raise i (lower i n)
    rw [hc] at h
    exact h.symm
  have hwl : W (lower i n) = W n - 1 := by
    have htR : (total (lower i n):ℝ)+1 = (total n:ℝ) := by exact_mod_cast ht
    dsimp [W]
    linarith
  have hw := W_pos n
  have hr0 : 0 ≤ W (lower i n)/W n := div_nonneg (W_pos _).le hw.le
  have hr1 : W (lower i n)/W n ≤ 1 := (div_le_one hw).mpr (W_lower_le i n)
  have he := abs_pow_sub_pow_le (a := W (lower i n)/W n) (b := (1:ℝ)) (n := s)
  simp only [one_pow, abs_of_nonneg hr0, abs_one, max_eq_right hr1, one_pow, mul_one] at he
  have hd : |W (lower i n)/W n-1| = (W n)⁻¹ := by
    rw [abs_of_nonpos (by linarith : W (lower i n)/W n-1 ≤ 0), hwl]
    field_simp
    ring
  rw [hd] at he
  calc
    |Real.sqrt (n i : ℝ) * ((W (lower i n)/W n)^s-1)|
        = Real.sqrt (n i : ℝ) * |(W (lower i n)/W n)^s-1| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ W n * ((W n)⁻¹ * (s:ℝ)) :=
      mul_le_mul (sqrt_coord_le_W i n) he (abs_nonneg _) hw.le
    _ = (s:ℝ) := by field_simp

/-- Uniform quadratic bound for the actual normalized creation commutator. -/
theorem creationComm_sqNorm_le (s : ℕ) (i : Option V) (ψ : Core V) :
    sqNorm (creationComm s i ψ) ≤ ((s:ℝ)*2^(s-1))^2 * sqNorm ψ := by
  rw [creationComm_coeff]
  unfold sqNorm
  rw [qform_emb, qform_diag]
  simp only [qform, Finsupp.sum, one_mul, Complex.normSq_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have h := abs_le.mp (creation_entry_bound s i n)
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  nlinarith [sq_nonneg ((s:ℝ)*2^(s-1) -
    Real.sqrt ((n i : ℝ)+1)*(((W n+1)/W n)^s-1))]

/-- Uniform quadratic bound for the actual normalized annihilation commutator. -/
theorem annihilationComm_sqNorm_le (s : ℕ) (i : Option V) (ψ : Core V) :
    sqNorm (annihilationComm s i ψ) ≤ (s:ℝ)^2 * sqNorm ψ := by
  rw [annihilationComm_coeff, sqNorm_annihilation, qform_diag]
  simp only [sqNorm, qform, Finsupp.sum, one_mul, Complex.normSq_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have h := abs_le.mp (annihilation_entry_bound s i n)
  have hs := Real.sq_sqrt (Nat.cast_nonneg (n i) : 0 ≤ (n i : ℝ))
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  nlinarith [sq_nonneg ((s:ℝ) -
    Real.sqrt (n i : ℝ)*((W (lower i n)/W n)^s-1))]


omit [Fintype V] in
lemma sqNorm_nonneg (ψ : Core V) : 0 ≤ sqNorm ψ := by
  apply Finset.sum_nonneg
  intro n hn
  simpa only [one_mul] using Complex.normSq_nonneg (ψ n)

omit [Fintype V] in
lemma coreNorm_sq (ψ : Core V) : coreNorm ψ ^ 2 = sqNorm ψ :=
  Real.sq_sqrt (sqNorm_nonneg ψ)

/-- Unsquared l2 bound for [W^s,c_i]W^(-s), on the concrete core. -/
theorem creationComm_coreNorm_le (s : ℕ) (i : Option V) (ψ : Core V) :
    coreNorm (creationComm s i ψ) ≤ ((s:ℝ)*2^(s-1)) * coreNorm ψ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]
  exact creationComm_sqNorm_le s i ψ

/-- Unsquared l2 bound for [W^s,a_i]W^(-s), on the concrete core. -/
theorem annihilationComm_coreNorm_le (s : ℕ) (i : Option V) (ψ : Core V) :
    coreNorm (annihilationComm s i ψ) ≤ (s:ℝ) * coreNorm ψ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg s) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]
  exact annihilationComm_sqNorm_le s i ψ

end AbPhLean.C143UncappedLadderCore
