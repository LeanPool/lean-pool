/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Basic
public import LeanPool.YuHalfStability.QStab.Fourier.HCAux

/-!
# Hypercontractivity for `p = 4, 6` and Rademacher moments (blueprint F4, F5)

Contracts:
* Bonami's hypercontractive inequality `‖T_σ h‖_p ≤ ‖h‖_2` for `(p, σ²) = (4, 1/3), (6, 1/5)`,
stated without
  `rpow` as `E (T_σ h)^4 ≤ (E h²)²` and `E (T_σ h)^6 ≤ (E h²)³` ((M) (7.1), [17, Ch. 9]); suggested
  proof:
  induction over coordinates, the two-point coefficient comparison, Minkowski in `L²`/`L³`.
* The consequence (7.2) for functions supported on Fourier levels `≥ d`.
* Moments of Rademacher sums `Z = Σ_i b_i x_i`: exact `E Z^{2m}` for `m ≤ 5` in power sums
  `σ_p = Σ_i b_i^p` ((M) Lemma 7.5 proof), and `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m` ((M) Lemma 7.4).

Proofs (worker W3; helpers in `QStab/Fourier/HCAux.lean`, namespace `QStab.HC`):
* Bonami: induction over the coordinates (`HC.cube_induction`); writing `h = a + x_new b`, one has
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequality bounds the average over `x_new` of
  `(T_σ h)^{2k}` by `((T_σ a)² + (T_σ b)²)^k`, and Minkowski in `L^k` (`k = 2, 3`, polynomial forms
  of Cauchy–Schwarz/Hölder) plus the induction hypothesis give `(E a² + E b²)^k = (E h²)^k`.
* (7.2): `T_ρ = T_σ T_{ρ/σ}` with `σ² = 1/(p-1)` (semigroup law `HC.T_T`, from the Walsh expansion),
and
  `E (T_τ h)² = Σ_S τ^{2|S|} hHat(S)² ≤ τ^{2d} E h²` (`HC.E_T_sq_le_of_level`); `ρ = 0` needs no
  special case.
* Rademacher moments: induction over the coordinates (`HC.radSum_induction`); adding a coordinate
with
  weight `β` gives `E Z^{2k} = Σ_j C(2k,2j) β^{2j} E Z'^{2k-2j}` (odd powers cancel). The exact
  moments
  follow by `ring`; the Gaussian domination uses `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`
  (`HC.choose_mul_dfac_le`) and the binomial theorem.
-/

@[expose] public section

namespace QStab

open Finset

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Hypercontractivity -/

theorem hypercontractive_four {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 :=
  HC.hc4_all hσ ι h

theorem hypercontractive_six {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 :=
  HC.hc6_all hσ ι h

/-- (M) (7.2) for `p = 4`: if `hHat(S) = 0` for `|S| < d` and `3ρ² ≤ 1`, then
`E (T_ρ h)^4 ≤ (3ρ²)^{2d} (E h²)²`. -/
theorem hypercontractive_four_level {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
  -- `T_ρ = T_σ T_τ` with `σ = √3/3 = 3^{-1/2}` and `τ = √3 ρ`.
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 3 / 3) ^ 2 ≤ 1 / 3 := by
    rw [div_pow, hs3]
    norm_num
  have hτ : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, hs3]
  have hστ : Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = ρ := by
    rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = Real.sqrt 3 ^ 2 / 3 * ρ by ring, hs3]
    ring
  have hT : (fun x => T ρ h x ^ 4) =
      (fun x => T (Real.sqrt 3 / 3) (T (Real.sqrt 3 * ρ) h) x ^ 4) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_four hσ (T (Real.sqrt 3 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 3 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) ^ 2 := h1
    _ ≤ ((3 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 2 := by gcongr
    _ = (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]

/-- (M) (7.2) for `p = 6`: if `hHat(S) = 0` for `|S| < d` and `5ρ² ≤ 1`, then
`E (T_ρ h)^6 ≤ (5ρ²)^{3d} (E h²)³`. -/
theorem hypercontractive_six_level {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
  -- `T_ρ = T_σ T_τ` with `σ = √5/5 = 5^{-1/2}` and `τ = √5 ρ`.
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 5 / 5) ^ 2 ≤ 1 / 5 := by
    rw [div_pow, hs5]
    norm_num
  have hτ : (Real.sqrt 5 * ρ) ^ 2 = 5 * ρ ^ 2 := by rw [mul_pow, hs5]
  have hστ : Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = ρ := by
    rw [show Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = Real.sqrt 5 ^ 2 / 5 * ρ by ring, hs5]
    ring
  have hT : (fun x => T ρ h x ^ 6) =
      (fun x => T (Real.sqrt 5 / 5) (T (Real.sqrt 5 * ρ) h) x ^ 6) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_six hσ (T (Real.sqrt 5 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 5 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) ^ 3 := h1
    _ ≤ ((5 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 3 := by gcongr
    _ = (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm d 3]

/-! ## Rademacher sums -/

/-- The Rademacher sum `Z(x) = Σ_i b_i x_i`. -/
def radSum (b : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, b i * sgn (x i)

/-- Power sums `σ_p = Σ_i b_i^p`. -/
def powSum (b : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

namespace HC

section Rad

variable {α : Type u} [Fintype α]

lemma radSum_ocons (b : Option α → ℝ) (c : Bool) (x : α → Bool) :
    radSum b (ocons c x) = radSum (fun i => b (some i)) x + b none * sgn c := by
  simp only [radSum, Fintype.sum_option, ocons_none, ocons_some]
  ring

lemma pow_sum_option (b : Option α → ℝ) (p : ℕ) :
    powSum b p = b none ^ p + powSum (fun i => b (some i)) p := by
  simp only [powSum, Fintype.sum_option]

lemma pow_sum_two_nonneg (b : α → ℝ) : 0 ≤ powSum b 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (b i)

/-- Adding a coordinate of weight `β = b none`: `E Z^k = E[((Z' + β)^k + (Z' - β)^k)/2]`. -/
lemma E_radSum_pow_option [DecidableEq α] (b : Option α → ℝ) (k : ℕ) :
    E (fun x => radSum b x ^ k) = E (fun x => ((radSum (fun i => b (some i)) x + b none) ^ k +
      (radSum (fun i => b (some i)) x - b none) ^ k) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  simp only [radSum_ocons, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
    ← sub_eq_add_neg]

variable {β : Type*} [Fintype β]

lemma radSum_comp_equiv (e : α ≃ β) (b : β → ℝ) (x : α → Bool) :
    radSum (b ∘ e) x = radSum b (x ∘ e.symm) := by
  unfold radSum
  rw [← Equiv.sum_comp e (fun j => b j * sgn ((x ∘ e.symm) j))]
  simp

lemma pow_sum_comp_equiv (e : α ≃ β) (b : β → ℝ) (p : ℕ) : powSum (b ∘ e) p = powSum b p := by
  unfold powSum
  exact Equiv.sum_comp e (fun j => b j ^ p)

end Rad

/-- Induction principle for statements about the moments `k ↦ E Z^k` and power sums `p ↦ σ_p` of a
Rademacher sum, over all finite index types. -/
theorem radSum_induction {Φ : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h_empty : Φ (fun k => (0 : ℝ) ^ k) (fun _ => 0))
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α] (b : Option α → ℝ),
      Φ (fun k => E (fun x => radSum (fun i => b (some i)) x ^ k))
        (powSum (fun i => b (some i))) →
      Φ (fun k => E (fun x => radSum b x ^ k)) (powSum b))
    (α : Type u) [Fintype α] [DecidableEq α] (b : α → ℝ) :
    Φ (fun k => E (fun x => radSum b x ^ k)) (powSum b) := by
  revert b
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ b : α → ℝ, Φ (fun k => E (fun x => radSum b x ^ k)) (powSum b)) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα b
    have h1 := hα (b ∘ e)
    have hm : (fun k => E (fun x => radSum (b ∘ e) x ^ k)) =
        (fun k => E (fun x => radSum b x ^ k)) := by
      funext k
      rw [← E_comp_equiv e (fun z => radSum b z ^ k)]
      congr 1
      funext x
      rw [radSum_comp_equiv]
    have hp : powSum (b ∘ e) = powSum b := funext fun p => pow_sum_comp_equiv e b p
    rwa [hm, hp] at h1
  · intro α _ _ _ b
    have hm : (fun k => E (fun x => radSum b x ^ k)) = fun k => (0 : ℝ) ^ k := by
      funext k
      rw [E_of_isEmpty _ (fun _ => true)]
      simp [radSum]
    have hp : powSum b = fun _ => 0 := by
      funext p
      simp [powSum]
    rw [hm, hp]
    exact h_empty
  · intro α _ _ ih b
    exact h_option α b (ih _)

end HC

theorem E_radSum_pow_two (b : ι → ℝ) : E (fun x => radSum b x ^ 2) = powSum b 2 := by
  refine HC.radSum_induction (Φ := fun M s => M 2 = s 2) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  rw [HC.E_radSum_pow_option, HC.pow_sum_option, ← ih]
  generalize radSum (fun i => b (some i)) = z
  rw [show (fun x => ((z x + b none) ^ 2 + (z x - b none) ^ 2) / 2) =
    (fun x => z x ^ 2 + b none ^ 2) from funext fun x => by ring, E_add, E_const]
  ring

theorem E_radSum_pow_four (b : ι → ℝ) :
    E (fun x => radSum b x ^ 4) = 3 * powSum b 2 ^ 2 - 2 * powSum b 4 := by
  refine HC.radSum_induction (Φ := fun M s => M 4 = 3 * s 2 ^ 2 - 2 * s 4) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 ⊢
  rw [show (fun x => ((z x + b none) ^ 4 + (z x - b none) ^ 4) / 2) =
    (fun x => z x ^ 4 + 6 * b none ^ 2 * z x ^ 2 + b none ^ 4) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2]
  ring

theorem E_radSum_pow_six (b : ι → ℝ) :
    E (fun x => radSum b x ^ 6) =
      15 * powSum b 2 ^ 3 - 30 * powSum b 2 * powSum b 4 + 16 * powSum b 6 := by
  refine HC.radSum_induction (Φ := fun M s => M 6 = 15 * s 2 ^ 3 - 30 * s 2 * s 4 + 16 * s 6)
    (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 ⊢
  rw [show (fun x => ((z x + b none) ^ 6 + (z x - b none) ^ 6) / 2) =
    (fun x => z x ^ 6 + 15 * b none ^ 2 * z x ^ 4 + 15 * b none ^ 4 * z x ^ 2 + b none ^ 6) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4]
  ring

theorem E_radSum_pow_eight (b : ι → ℝ) :
    E (fun x => radSum b x ^ 8) =
      105 * powSum b 2 ^ 4 - 420 * powSum b 2 ^ 2 * powSum b 4 + 140 * powSum b 4 ^ 2 +
        448 * powSum b 2 * powSum b 6 - 272 * powSum b 8 := by
  refine HC.radSum_induction (Φ := fun M s => M 8 = 105 * s 2 ^ 4 - 420 * s 2 ^ 2 * s 4 +
    140 * s 4 ^ 2 + 448 * s 2 * s 6 - 272 * s 8) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 ⊢
  rw [show (fun x => ((z x + b none) ^ 8 + (z x - b none) ^ 8) / 2) =
    (fun x => z x ^ 8 + 28 * b none ^ 2 * z x ^ 6 + 70 * b none ^ 4 * z x ^ 4 +
      28 * b none ^ 6 * z x ^ 2 + b none ^ 8) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6]
  ring

theorem E_radSum_pow_ten (b : ι → ℝ) :
    E (fun x => radSum b x ^ 10) =
      945 * powSum b 2 ^ 5 - 6300 * powSum b 2 ^ 3 * powSum b 4 +
        6300 * powSum b 2 * powSum b 4 ^ 2 + 10080 * powSum b 2 ^ 2 * powSum b 6 -
        6720 * powSum b 4 * powSum b 6 - 12240 * powSum b 2 * powSum b 8 + 7936 * powSum b 10
          := by
  refine HC.radSum_induction (Φ := fun M s => M 10 = 945 * s 2 ^ 5 - 6300 * s 2 ^ 3 * s 4 +
    6300 * s 2 * s 4 ^ 2 + 10080 * s 2 ^ 2 * s 6 - 6720 * s 4 * s 6 - 12240 * s 2 * s 8 +
    7936 * s 10) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  have h8 := E_radSum_pow_eight (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 h8 ⊢
  rw [show (fun x => ((z x + b none) ^ 10 + (z x - b none) ^ 10) / 2) =
    (fun x => z x ^ 10 + 45 * b none ^ 2 * z x ^ 8 + 210 * b none ^ 4 * z x ^ 6 +
      210 * b none ^ 6 * z x ^ 4 + 45 * b none ^ 8 * z x ^ 2 + b none ^ 10) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6, h8]
  ring

/-- Gaussian domination of even moments: `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m`. -/
theorem E_radSum_pow_le (b : ι → ℝ) (m : ℕ) :
    E (fun x => radSum b x ^ (2 * m)) ≤ ((2 * m - 1).doubleFactorial : ℝ) * powSum b 2 ^ m := by
  refine HC.radSum_induction
    (Φ := fun M s => ∀ k : ℕ, M (2 * k) ≤ ((2 * k - 1).doubleFactorial : ℝ) * s 2 ^ k)
    ?_ ?_ ι b m
  · intro k
    rcases k with _ | k
    · simp
    · simp
  · intro α _ _ b ih k
    simp only at ih ⊢
    rw [HC.E_radSum_pow_option, HC.E_even_part, HC.pow_sum_option, add_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoef : ((2 * k).choose (2 * j) : ℝ) * ((2 * (k - j) - 1).doubleFactorial : ℝ) ≤
        (k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
      exact_mod_cast HC.choose_mul_dfac_le k j hjk
    have hs := HC.pow_sum_two_nonneg (fun i => b (some i))
    have hβ : 0 ≤ b none ^ (2 * j) := by
      rw [pow_mul]
      positivity
    have hprod : 0 ≤ b none ^ (2 * j) * powSum (fun i => b (some i)) 2 ^ (k - j) :=
      mul_nonneg hβ (pow_nonneg hs _)
    calc ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          E (fun x => radSum (fun i => b (some i)) x ^ (2 * (k - j)))
        ≤ ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          (((2 * (k - j) - 1).doubleFactorial : ℝ) *
            powSum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_left (ih (k - j)) (mul_nonneg (Nat.cast_nonneg _) hβ)
      _ = ((2 * k).choose (2 * j) * ((2 * (k - j) - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * powSum (fun i => b (some i)) 2 ^ (k - j)) := by ring
      _ ≤ ((k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * powSum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_right hcoef hprod
      _ = ((2 * k - 1).doubleFactorial : ℝ) * ((b none ^ 2) ^ j *
          powSum (fun i => b (some i)) 2 ^ (k - j) * (k.choose j : ℝ)) := by
        rw [← pow_mul]
        ring

end QStab
