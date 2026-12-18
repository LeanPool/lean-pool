/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.FiniteRegion

/-! # Obstruction to a persistent positive error

A uniform positive lower bound would drive the endpoint sum arbitrarily
negative. Then the nonnegative total material intensity would eventually
be negative as well. Neither periodicity nor bounded growth is assumed.
-/

@[expose] public section

noncomputable section
namespace Dent.Dynamic
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate
open LeanEinstein.Stage2 (nativeEnergy)

/-- Signed endpoint sum including the current support. -/
def pool (k a b n) := sumAt (k + n + 1) (reserve (whole k a b) n)
/-- Total material power on the support. -/
def amount (k a b n) := sumAt (k+n) (powerAt (whole k a b n))
/-- Full signed readout error, including the outer rim. -/
def residual (k a b n) := sumAt (k + n + 2) (excess (whole k a b) n)

theorem extend {s r : ℕ} (sr : s ≤ r) (f : Site → ℝ)
    (z : ∀ i, ¬ inside s i → f i = 0) : sumAt s f = sumAt r f := by
  apply Finset.sum_subset
  · intro i hi; exact (mem_box _ _).mpr (inc ((mem_box _ _).mp hi) sr)
  · exact fun i _ hi => z i (fun h => hi ((mem_box _ _).mpr h))

theorem drops (k a b n) :
    residual k a b n ≤ pool k a b n - pool k a b (n+1) := by
  let w := whole k a b
  have e : pool k a b n = sumAt (k + n + 2) (reserve w n) := by
    apply extend (by omega)
    intro i hi
    have u : EqualAt (w (n+1)) quiet i :=
      support k a b _ (fun h => hi (inc h (by omega)))
    unfold w at u
    simp [reserve, endpoint, dot, powerAt, u.1, u.2.1, quiet, wt]
  have p : 0 ≤ sumAt (k + n + 2) (chargeOff w n) :=
    Finset.sum_nonneg fun i _ => (show 0 ≤ 3*(powerAt (w (n+1)) i)^2/4 by positivity).trans
      (paid _ _ _)
  rw [e, pool, ← Nat.add_assoc]
  exact le_trans (le_add_of_nonneg_right p) (instant k a b n _ le_rfl).le

theorem speed (k a b n) :
    amount k a b (n+1) - amount k a b n ≤ 4*h^2 * pool k a b n := by
  let w := whole k a b
  have e : amount k a b n = sumAt (k + n + 1) (powerAt (w n)) := by
    apply extend (by omega)
    intro i hi
    have u : EqualAt (w n) quiet i := support k a b _ hi
    unfold w at u
    simp [powerAt, u.1, u.2.1, quiet, wt]
  rw [e, amount, ← Nat.add_assoc, pool, sumAt, sumAt, sumAt, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let x := w n
  let y := w (n+1)
  change powerAt y i - powerAt x i ≤ 4*h^2 * endpoint x y i
  have q : 4*h^2*endpoint x y i - (powerAt y i - powerAt x i) =
      wt (y.p i-x.p i)+wt (y.u i-x.u i) := by
    simp [powerAt, endpoint, dot, h, wt, Complex.normSq_apply, Complex.mul_re]; ring
  apply sub_nonneg.mp
  rw [q]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem eventual_loss (f : ℕ → ℝ) (t : ℕ) (c : ℝ) (p : 0 < c)
    (a : ∀ n ≥ t, f (n + 1) ≤ f n - c) : ∃ n ≥ t, f n < 0 := by
  have e (j : ℕ) : f (t+j) ≤ f t - j*c := by
    induction j with
    | zero => simp
    | succ j h =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith only [h, a (t+j) (by omega)]
  obtain ⟨j, r⟩ := exists_nat_gt (f t / c)
  exact ⟨t+j, by omega, lt_of_le_of_lt (e j) (by linarith [(div_lt_iff₀ p).mp r])⟩

/-- No fixed positive floor can persist forever, even if the fields grow.
The measured region includes the moving support and its entire rim. -/
theorem no_floor (k a b t) (c : ℝ) (p : 0 < c) :
    ∃ n ≥ t, residual k a b n < c := by
  by_contra! bad
  have f (n) (l : t ≤ n) : pool k a b (n+1) ≤ pool k a b n - c := by
    linarith only [bad n l, drops k a b n]
  obtain ⟨m, g, r⟩ := eventual_loss _ t c p f
  have low (j) (v : m ≤ j) : pool k a b j ≤ pool k a b m := by
    induction j, v using Nat.le_induction with
    | base => exact le_rfl
    | succ j v h => linarith only [h, f j (by omega), p]
  have e (n) (l : m ≤ n) :
      amount k a b (n+1) ≤ amount k a b n - (-(4*h^2*pool k a b m)) := by
    have u := speed k a b n
    have z := mul_le_mul_of_nonneg_left (low n l) (show 0 ≤ 4*h^2 by positivity)
    linarith only [u, z]
  have z : 0 < -(4*h^2*pool k a b m) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num [h]) r)
  obtain ⟨n,_, u⟩ := eventual_loss _ m _ z e
  have j : 0 ≤ amount k a b n := Finset.sum_nonneg fun i _ =>
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact (not_lt.mpr j) u

end Dent.Dynamic
