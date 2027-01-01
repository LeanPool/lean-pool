/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Evaluation

/-! # Order of killed path payoffs -/

@[expose] public section

open Matrix

namespace C19FeynmanKac

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- Increasing every nonnegative transition weight and terminal payoff
cannot reduce the total weight of paths of a fixed length. -/
theorem pathPayoff_mono (P Q : Matrix X X ℝ) (f g : X → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (hPQ : ∀ x y, P x y ≤ Q x y)
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (n : ℕ) (x : X) : pathPayoff P f n x ≤ pathPayoff Q g n x := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
    change (∑ y, P x y * pathPayoff P f n y) ≤
      ∑ y, Q x y * pathPayoff Q g n y
    apply Finset.sum_le_sum
    intro y _
    calc
      P x y * pathPayoff P f n y ≤ P x y * pathPayoff Q g n y :=
        mul_le_mul_of_nonneg_left (ih y) (hP x y)
      _ ≤ Q x y * pathPayoff Q g n y :=
        mul_le_mul_of_nonneg_right (hPQ x y)
          (pathPayoff_nonneg Q g hQ (fun z => le_trans (hf z) (hfg z)) n y)

/-- Adding nonnegative killing to the same C19 walk can only lower a
one-step transition weight. Coincident periodic destinations are retained. -/
theorem transition_antitone_potential (L : ℕ)
    (V U : Site L → ℝ) (hVU : ∀ x, V x ≤ U x)
    {rate : ℝ} (hrate : 0 < rate) (x y : Site L) :
    transition L U rate x y ≤ transition L V rate x y := by
  unfold transition
  by_cases h : x = y
  · subst y
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq]
    apply add_le_add_right
    have hsum : (24 / 19 : ℝ) + V x ≤ 24 / 19 + U x :=
      add_le_add_right (hVU x) _
    exact sub_le_sub_left (div_le_div_of_nonneg_right hsum hrate.le) _
  · simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ h]

/-- The killed path formula is pointwise antitone in the declared static
potential at every finite trial length. -/
theorem periodic_path_antitone_potential (L : ℕ) [NeZero L]
    (V U f : Site L → ℝ) {rate : ℝ}
    (hrate : 0 < rate) (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hU : ∀ x, 24 / 19 + U x ≤ rate)
    (hVU : ∀ x, V x ≤ U x) (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : Site L) :
    pathPayoff (transition L U rate) f n x ≤
      pathPayoff (transition L V rate) f n x := by
  exact pathPayoff_mono _ _ f f
    (transition_nonneg L U hrate hU)
    (transition_nonneg L V hrate hV)
    (transition_antitone_potential L V U hVU hrate)
    hf (fun _ => le_rfl) n x

/-- The imaginary-time semigroup preserves nonnegative terminal payoffs
under a nonnegative killing potential. -/
theorem periodic_payoff_nonneg (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (_hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hf : ∀ x, 0 ≤ f x) (x : Site L) :
    0 ≤ ((NormedSpace.exp (t • generator L V) *ᵥ f) x) := by
  have hsum := periodic_feynman_kac_path L V f hrate.ne' t x
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg
    (poissonWeight_nonneg (mul_nonneg ht hrate.le) n)
    (pathPayoff_nonneg _ _ (transition_nonneg L V hrate hV) hf n x)

/-- The exact Poisson path formula is antitone in its static killing
potential when both experiments use the same admissible trial rate. -/
theorem periodic_payoff_antitone_potential (L : ℕ) [NeZero L]
    (V U f : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hU : ∀ x, 24 / 19 + U x ≤ rate)
    (hVU : ∀ x, V x ≤ U x) (hf : ∀ x, 0 ≤ f x)
    (x : Site L) :
    ((NormedSpace.exp (t • generator L U) *ᵥ f) x) ≤
      ((NormedSpace.exp (t • generator L V) *ᵥ f) x) := by
  have hsumU := periodic_feynman_kac_path L U f hrate.ne' t x
  have hsumV := periodic_feynman_kac_path L V f hrate.ne' t x
  have hterms (n : ℕ) :
      poissonWeight (t * rate) n * pathPayoff (transition L U rate) f n x ≤
        poissonWeight (t * rate) n * pathPayoff (transition L V rate) f n x :=
    mul_le_mul_of_nonneg_left
      (periodic_path_antitone_potential L V U f hrate hV hU hVU hf n x)
      (poissonWeight_nonneg (mul_nonneg ht hrate.le) n)
  have hbound := hsumU.summable.tsum_le_tsum hterms hsumV.summable
  rwa [hsumU.tsum_eq, hsumV.tsum_eq] at hbound

/-- A bounded payoff stays in the same interval at every positive
imaginary time. This is a sub-Markov estimate, including self-jumps. -/
theorem periodic_payoff_bounds (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t c : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ c)
    (x : Site L) :
    0 ≤ ((NormedSpace.exp (t • generator L V) *ᵥ f) x) ∧
      ((NormedSpace.exp (t • generator L V) *ᵥ f) x) ≤ c := by
  constructor
  · exact periodic_payoff_nonneg L V f hrate ht hV0 hV (fun y => (hf y).1) x
  · have hsum := periodic_feynman_kac_path L V f hrate.ne' t x
    rw [← hsum.tsum_eq]
    have hweight := poissonWeight_hasSum_one (mul_nonneg ht hrate.le)
    have hterms (n : ℕ) :
        poissonWeight (t * rate) n * pathPayoff (transition L V rate) f n x ≤
          poissonWeight (t * rate) n * c :=
      mul_le_mul_of_nonneg_left
        (periodic_pathPayoff_bounds L V f hrate hV0 hV hc hf n x).2
        (poissonWeight_nonneg (mul_nonneg ht hrate.le) n)
    have hright : HasSum (fun n : ℕ => poissonWeight (t * rate) n * c) c := by
      simpa only [mul_comm, mul_one] using hweight.mul_right c
    have hbound := hsum.summable.tsum_le_tsum hterms hright.summable
    rwa [hright.tsum_eq] at hbound

/-- The same killed C19 evolution is monotone in its terminal payoff.
This is needed to compare successive time intervals without interpreting
imaginary-time evolution as a new native update rule. -/
theorem periodic_payoff_mono_terminal (L : ℕ) [NeZero L]
    (V f g : Site L → ℝ) {rate t : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (x : Site L) :
    ((NormedSpace.exp (t • generator L V) *ᵥ f) x) ≤
      ((NormedSpace.exp (t • generator L V) *ᵥ g) x) := by
  have hsumF := periodic_feynman_kac_path L V f hrate.ne' t x
  have hsumG := periodic_feynman_kac_path L V g hrate.ne' t x
  have hP := transition_nonneg L V hrate hV
  have hterm (n : ℕ) :
      poissonWeight (t * rate) n * pathPayoff (transition L V rate) f n x ≤
        poissonWeight (t * rate) n * pathPayoff (transition L V rate) g n x :=
    mul_le_mul_of_nonneg_left
      (pathPayoff_mono _ _ f g hP hP (fun _ _ => le_rfl) hf hfg n x)
      (poissonWeight_nonneg (mul_nonneg ht hrate.le) n)
  have hbound := hsumF.summable.tsum_le_tsum hterm hsumG.summable
  rwa [hsumF.tsum_eq, hsumG.tsum_eq] at hbound

end
end C19FeynmanKac
