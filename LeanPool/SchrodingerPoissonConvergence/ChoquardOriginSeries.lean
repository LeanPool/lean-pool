/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # A convergent series at the radial Choquard shooting origin

Write `s = r²` in the regular three-dimensional radial shooting equations
of Choquard, Stubbe and Vuffray. The equations for the functions of `s`
have the differential operator `4 s f'' + 6 f'`. Its coefficient on the
next Taylor term is `(n+1)(4n+6)`, which is strictly positive.
The origin construction is analytic and applies at each positive shooting
amplitude. Selecting a globally decaying amplitude is a separate problem.
-/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset
noncomputable section

/-- Positive divisor in the regular radial power-series recurrence. -/
def radialDenominator (n : ℕ) : ℝ := ((n : ℝ) + 1) * (4 * (n : ℝ) + 6)

/-- The coupled regular-origin coefficients in `s = r²`. -/
def choquardOriginCoeff (a : ℝ) (n : ℕ) : ℝ × ℝ :=
  match n with
  | 0 => (a, 0)
  | n + 1 =>
    (( (∑ j : Fin (n + 1), (choquardOriginCoeff a j).2 * (choquardOriginCoeff a (n - j.val)).1) -
        (choquardOriginCoeff a n).1) / radialDenominator n,
     (∑ j : Fin (n + 1), (choquardOriginCoeff a j).1 * (choquardOriginCoeff a (n - j.val)).1) /
       radialDenominator n)
termination_by n
decreasing_by
  all_goals omega

/-- Both coefficient equations follow from the same sequence, including
    the term from the normalized value of the potential at the origin. -/
theorem choquard_origin_coefficient_equations (a : ℝ) (n : ℕ) :
    radialDenominator n * (choquardOriginCoeff a (n + 1)).1 =
      (∑ j : Fin (n + 1), (choquardOriginCoeff a j).2 * (choquardOriginCoeff a (n - j.val)).1) -
        (choquardOriginCoeff a n).1 ∧
    radialDenominator n * (choquardOriginCoeff a (n + 1)).2 =
      ∑ j : Fin (n + 1), (choquardOriginCoeff a j).1 * (choquardOriginCoeff a (n - j.val)).1 := by
  have ht : 0 < radialDenominator n := by unfold radialDenominator; positivity
  rw [choquardOriginCoeff]
  constructor <;> dsimp only <;> rw [mul_comm, div_mul_cancel₀ _ ht.ne']

/-- An elementary majorant controls both radial power series with one
    constant. It gives a nonzero common convergence radius. -/
theorem choquard_origin_coeff_bound (a M : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M) (n : ℕ) :
    |(choquardOriginCoeff a n).1| ≤ M ^ (n + 1) ∧ |(choquardOriginCoeff a n).2| ≤ M ^ (n + 1) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [choquardOriginCoeff]
      exact ⟨by simpa using ha, by simpa using hM₀⟩
    | succ n =>
      have hd : 0 < radialDenominator n := by unfold radialDenominator; positivity
      have hn : ((n : ℝ) + 1) + 1 ≤ radialDenominator n := by
        have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        unfold radialDenominator
        nlinarith only [hn₀, sq_nonneg (n : ℝ)]
      have hp (j : Fin (n + 1)) : M ^ (j.val + 1) * M ^ (n - j.val + 1) = M ^ (n + 2) := by
        rw [← pow_add]
        congr 1
        have hj := j.isLt
        omega
      have hu (j : Fin (n + 1)) :
          |(choquardOriginCoeff a j).2 * (choquardOriginCoeff a (n - j.val)).1| ≤ M ^ (n + 2) := by
        rw [abs_mul, ← hp j]
        exact mul_le_mul ((ih j j.isLt).2) ((ih _ (by omega)).1) (abs_nonneg _) (by positivity)
      have hv (j : Fin (n + 1)) :
          |(choquardOriginCoeff a j).1 * (choquardOriginCoeff a (n - j.val)).1| ≤ M ^ (n + 2) := by
        rw [abs_mul, ← hp j]
        exact mul_le_mul ((ih j j.isLt).1) ((ih _ (by omega)).1) (abs_nonneg _) (by positivity)
      have hs {f : Fin (n + 1) → ℝ} (hf : ∀ j, |f j| ≤ M ^ (n + 2)) :
          |∑ j, f j| ≤ ((n : ℝ) + 1) * M ^ (n + 2) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] using
          (sum_le_sum (s := univ) (fun j _ => hf j))
      have hprev : |(choquardOriginCoeff a n).1| ≤ M ^ (n + 2) :=
        ((ih n (Nat.lt_succ_self n)).1).trans (pow_le_pow_right₀ hM (by omega))
      rw [choquardOriginCoeff]
      constructor
      · dsimp only
        rw [abs_div, abs_of_pos hd]
        apply (div_le_iff₀ hd).mpr
        refine (abs_sub _ _).trans ((add_le_add (hs hu) hprev).trans ?_)
        linarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hM₀ (n + 2))]
      · dsimp only
        rw [abs_div, abs_of_pos hd]
        apply (div_le_iff₀ hd).mpr
        refine (hs hv).trans ?_
        linarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hM₀ (n + 2)),
          pow_nonneg hM₀ (n + 2)]

private theorem summable_of_geometric_coeff_bound (M : ℝ) (hM : 1 ≤ M)
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ M ^ (n + 1)) {s : ℝ} (hs : M * |s| < 1) :
    Summable (fun n => f n * s ^ n) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hsum : Summable (fun n : ℕ => M * (M * |s|) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hM₀ (abs_nonneg s)) hs).mul_left M
  apply Summable.of_norm_bounded hsum
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ M ^ (n + 1) * |s| ^ n := mul_le_mul_of_nonneg_right (hf n) (pow_nonneg (abs_nonneg s) n)
    _ = _ := by rw [pow_succ, mul_pow]; ring

/-- The regular-origin construction produces genuinely summable real
    series on `M |r²| < 1`, with both fields sharing the same radius. -/
theorem choquard_origin_series_summable (a M : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (s : ℝ) (hs : M * |s| < 1) :
    Summable (fun n => (choquardOriginCoeff a n).1 * s ^ n) ∧
    Summable (fun n => (choquardOriginCoeff a n).2 * s ^ n) :=
  ⟨summable_of_geometric_coeff_bound M hM _ (fun n => (choquard_origin_coeff_bound a M hM ha n).1)
    hs,
   summable_of_geometric_coeff_bound M hM _ (fun n => (choquard_origin_coeff_bound a M hM ha n).2)
     hs⟩

/-- Evaluated regular-origin profiles, written in the squared radial
    coordinate. Their first component starts at the shooting amplitude. -/
def choquardOriginSeries (a s : ℝ) : ℝ × ℝ :=
  (∑' n, (choquardOriginCoeff a n).1 * s ^ n, ∑' n, (choquardOriginCoeff a n).2 * s ^ n)

theorem choquard_origin_series_at_zero (a : ℝ) : choquardOriginSeries a 0 = (a, 0) := by
  have h (f : ℕ → ℝ) : (∑' n, f n * (0 : ℝ) ^ n) = f 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  rw [choquardOriginSeries, h, h, choquardOriginCoeff]

private theorem origin_series_hasDerivAt (M : ℝ) (hM : 1 ≤ M) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ M ^ (n + 1)) {s : ℝ} (hs : M * |s| < 1) :
    HasDerivAt (fun x => ∑' n, f n * x ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * f (n + 1) * s ^ n) s := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hs' : |s| < 1 / M := (lt_div_iff₀ hMpos).mpr (by rwa [mul_comm])
  obtain ⟨R, hsR, hR⟩ := exists_between hs'
  have hRp : 0 < R := (abs_nonneg s).trans_lt hsR
  have hMR : M * R < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hMpos).mp hR
  let q := M * R
  have hq : ‖q‖ < 1 := by
    change ‖M * R‖ < 1
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hMpos hRp)]
    exact hMR
  have hconst : Summable fun n : ℕ => q ^ n := summable_geometric_of_norm_lt_one hq
  have hlinear : Summable fun n : ℕ => (n : ℝ) * q ^ n := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hq)
  have hbound : Summable (fun n : ℕ => M ^ 2 * (((n : ℝ) + 1) * q ^ n)) := by
    simpa only [add_mul, one_mul] using (hlinear.add hconst).mul_left (M ^ 2)
  let g (n : ℕ) (x : ℝ) := f (n + 1) * x ^ (n + 1)
  let g' (n : ℕ) (x : ℝ) := ((n : ℝ) + 1) * f (n + 1) * x ^ n
  have hdiff (n : ℕ) (x : ℝ) : HasDerivAt (g n) (g' n x) x := by
    convert ((hasDerivAt_id x).pow (n + 1)).const_mul (f (n + 1)) using 1
    · funext y
      simp only [g, Pi.pow_apply, id_eq]
    · simp only [g', Nat.cast_succ, Nat.add_sub_cancel, id_eq, mul_one]
      ring
  have hmajor (n : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-R) R) :
      ‖g' n x‖ ≤ M ^ 2 * (((n : ℝ) + 1) * q ^ n) := by
    have habs : |x| ≤ R := (abs_lt.mpr hx).le
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    unfold g'
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hn, abs_pow]
    calc
      _ ≤ (((n : ℝ) + 1) * M ^ (n + 2)) * R ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf (n + 1)) hn)
          (pow_le_pow_left₀ (abs_nonneg _) habs _) (by positivity) (by positivity)
      _ = _ := by dsimp only [q]; rw [mul_pow, pow_add]; ring
  have hzero : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨neg_lt_zero.mpr hRp, hRp⟩
  have hsumZero : Summable (fun n => g n 0) := by simp [g]
  have hsum := hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected (fun n x _ => hdiff n x) hmajor hzero hsumZero
    (abs_lt.mp hsR)
  have heq : (fun x => ∑' n, f n * x ^ n) =ᶠ[nhds s]
      (fun x => f 0+∑' n, g n x) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hsR)] with x hx
    have hMx : M * |x| < 1 := (mul_lt_mul_of_pos_left (abs_lt.mpr hx) hMpos).trans hMR
    have h := (summable_of_geometric_coeff_bound M hM f hf hMx).sum_add_tsum_nat_add 1
    simpa only [Finset.sum_range_one, pow_zero, mul_one, g] using h.symm
  exact (hsum.const_add (f 0)).congr_of_eventuallyEq heq

/-- The regular-origin profiles have their termwise first derivatives on
    the same open interval. -/
theorem choquard_origin_series_derivatives (a M : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (s : ℝ) (hs : M * |s| < 1) :
    HasDerivAt (fun x => (choquardOriginSeries a x).1)
      (∑' n : ℕ, ((n : ℝ) + 1) * (choquardOriginCoeff a (n + 1)).1 * s ^ n) s ∧
    HasDerivAt (fun x => (choquardOriginSeries a x).2)
      (∑' n : ℕ, ((n : ℝ) + 1) * (choquardOriginCoeff a (n + 1)).2 * s ^ n) s :=
  ⟨origin_series_hasDerivAt M hM _ (fun n => (choquard_origin_coeff_bound a M hM ha n).1) hs,
   origin_series_hasDerivAt M hM _ (fun n => (choquard_origin_coeff_bound a M hM ha n).2) hs⟩

private theorem origin_shifted_bound (M : ℝ) (hM : 1 ≤ M) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ M ^ (n + 1)) (n : ℕ) :
    |((n : ℝ) + 1) * f (n + 1)| ≤ (2 * M ^ 2) ^ (n + 1) := by
  have hn : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
    have h : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
    exact_mod_cast h
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  calc
    _ ≤ 2 ^ (n + 1) * M ^ (n + 2) := mul_le_mul hn (hf (n + 1)) (abs_nonneg _) (by positivity)
    _ ≤ 2 ^ (n + 1) * M ^ (2 * (n + 1)) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hM (by omega)) (by positivity)
    _ = _ := by rw [mul_pow, pow_mul]

/-- On a smaller explicit common interval the two first-derivative
    series also differentiate termwise. -/
theorem choquard_origin_series_second_derivatives (a M : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (s : ℝ) (hs : (2 * M ^ 2) * |s| < 1) :
    HasDerivAt (fun x => ∑' n : ℕ, ((n : ℝ) + 1) * (choquardOriginCoeff a (n + 1)).1 * x ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * (choquardOriginCoeff a (n + 2)).1 * s ^
        n) s ∧
    HasDerivAt (fun x => ∑' n : ℕ, ((n : ℝ) + 1) * (choquardOriginCoeff a (n + 1)).2 * x ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * (choquardOriginCoeff a (n + 2)).2 * s ^
        n) s := by
  have h₂ : 1 ≤ 2 * M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 1)]
  constructor
  · simpa only [← mul_assoc] using origin_series_hasDerivAt (2 * M ^ 2) h₂ _
      (origin_shifted_bound M hM _ (fun n => (choquard_origin_coeff_bound a M hM ha n).1)) hs
  · simpa only [← mul_assoc] using origin_series_hasDerivAt (2 * M ^ 2) h₂ _
      (origin_shifted_bound M hM _ (fun n => (choquard_origin_coeff_bound a M hM ha n).2)) hs

private def radialSeries (f : ℕ → ℝ) (s : ℝ) : ℝ := ∑' n, f n * s ^ n

private def radialShift (f : ℕ → ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) * f (n + 1)

private theorem radial_series_mul (f g : ℕ → ℝ) (s : ℝ)
    (hf : Summable (fun n => f n * s ^ n)) (hg : Summable (fun n => g n * s ^ n)) :
    radialSeries f s * radialSeries g s =
      radialSeries (fun n => ∑ j : Fin (n + 1), f j * g (n - j.val)) s := by
  rw [radialSeries, radialSeries, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_iff.mpr hf) (summable_norm_iff.mpr hg)]
  unfold radialSeries
  apply tsum_congr
  intro n
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have h : j.val + (n - j.val) = n := by omega
  have hp : s ^ j.val * s ^ (n - j.val) = s ^ n := by rw [← pow_add, h]
  linear_combination f j * g (n - j.val) * hp

private theorem radial_series_differential_operator (f : ℕ → ℝ) (s : ℝ)
    (h₁ : Summable (fun n => radialShift f n * s ^ n))
    (h₂ : Summable (fun n => radialShift (radialShift f) n * s ^ n)) :
    4 * s * radialSeries (radialShift (radialShift f)) s + 6 * radialSeries (radialShift f) s =
      radialSeries (fun n => radialDenominator n * f (n + 1)) s := by
  let g := radialShift f
  have hsucc : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * g (n + 1) * s ^ (n + 1))) =
      (fun n => s * (radialShift g n * s ^ n)) := by
    funext n
    simp only [radialShift, Nat.cast_succ, pow_succ]
    ring
  have hg : Summable (fun n : ℕ => (n : ℝ) * g n * s ^ n) := by
    apply (summable_nat_add_iff 1).mp
    change Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * g (n + 1) * s ^ (n + 1)))
    rw [hsucc]
    exact h₂.mul_left s
  have hshift : s * radialSeries (radialShift g) s = ∑' n : ℕ, (n : ℝ) * g n * s ^ n := by
    have h := hg.sum_add_tsum_nat_add 1
    rw [hsucc, tsum_mul_left] at h
    simpa [radialSeries] using h
  rw [mul_assoc (4 : ℝ), hshift]
  unfold radialSeries
  rw [← tsum_mul_left, ← tsum_mul_left]
  rw [← (hg.mul_left 4).tsum_add (h₁.mul_left 6)]
  apply tsum_congr
  intro n
  dsimp only [g, radialShift, radialDenominator]
  ring

/-- On an explicit open interval the evaluated origin series satisfies
    both regular radial shooting equations in the squared coordinate. -/
theorem choquard_origin_shooting_equations (a M s : ℝ) (hM : 1 ≤ M) (ha : |a| ≤ M)
    (hs : (2 * (2 * M ^ 2) ^ 2) * |s| < 1) :
    let u := fun x => (choquardOriginSeries a x).1
    let w := fun x => (choquardOriginSeries a x).2
    4 * s * deriv (deriv u) s + 6 * deriv u s = (w s - 1) * u s ∧
    4 * s * deriv (deriv w) s + 6 * deriv w s = (u s) ^ 2 := by
  let u (n : ℕ) := (choquardOriginCoeff a n).1
  let w (n : ℕ) := (choquardOriginCoeff a n).2
  let N := 2 * M ^ 2
  have hN : 1 ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hMN : M ≤ N := by dsimp [N]; nlinarith only [hM, sq_nonneg (M - 1)]
  have hNN : N ≤ 2 * N ^ 2 := by nlinarith only [hN, sq_nonneg (N - 1)]
  have hsN : N * |s| < 1 := (mul_le_mul_of_nonneg_right hNN (abs_nonneg _)).trans_lt hs
  have hsM : M * |s| < 1 := (mul_le_mul_of_nonneg_right hMN (abs_nonneg _)).trans_lt hsN
  have h (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ M ^ (n + 1)) :
      4 * s * deriv (deriv (radialSeries f)) s + 6 * deriv (radialSeries f) s =
        radialSeries (fun n => radialDenominator n * f (n + 1)) s := by
    have h₁ := origin_shifted_bound M hM f hf
    have h₂ := origin_shifted_bound N hN (radialShift f) h₁
    have hd : deriv (radialSeries f) =ᶠ[nhds s] radialSeries (radialShift f) := by
      have hopen : IsOpen {x : ℝ | M * |x| < 1} :=
        isOpen_lt (continuous_const.mul continuous_abs) continuous_const
      filter_upwards [hopen.mem_nhds hsM] with x hx
      exact (origin_series_hasDerivAt M hM f hf hx).deriv
    have hd₁ := (origin_series_hasDerivAt M hM f hf hsM).deriv
    have hd₂ := (origin_series_hasDerivAt N hN (radialShift f) h₁ hsN).deriv
    change deriv (radialSeries f) s = radialSeries (radialShift f) s at hd₁
    change deriv (radialSeries (radialShift f)) s = radialSeries (radialShift (radialShift f)) s
      at hd₂
    rw [hd.deriv_eq, hd₁, hd₂]
    exact radial_series_differential_operator f s
      (summable_of_geometric_coeff_bound N hN _ h₁ hsN)
      (summable_of_geometric_coeff_bound (2 * N ^ 2) (hN.trans hNN) _ h₂ hs)
  have hu n := (choquard_origin_coeff_bound a M hM ha n).1
  have hw n := (choquard_origin_coeff_bound a M hM ha n).2
  have su := summable_of_geometric_coeff_bound M hM u hu hsM
  have sw := summable_of_geometric_coeff_bound M hM w hw hsM
  change (4 * s * deriv (deriv (radialSeries u)) s + 6 * deriv (radialSeries u) s =
    (radialSeries w s - 1) * radialSeries u s) ∧
    (4 * s * deriv (deriv (radialSeries w)) s + 6 * deriv (radialSeries w) s = radialSeries u s ^ 2)
  constructor
  · rw [h u hu, sub_mul, one_mul, radial_series_mul w u s sw su]
    unfold radialSeries
    have hprod : Summable (fun n => ∑ j ∈ range (n + 1),
        (w j * s ^ j) * (u (n - j) * s ^ (n - j))) := (summable_norm_sum_mul_range_of_summable_norm
      (summable_norm_iff.mpr sw) (summable_norm_iff.mpr su)).of_norm
    have hprod' : Summable (fun n => (∑ j : Fin (n + 1), w j * u (n - j.val)) * s ^ n) := by
      convert hprod using 1
      funext n
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      have hsum : j.val + (n - j.val) = n := by omega
      have hp : s ^ j.val * s ^ (n - j.val) = s ^ n := by rw [← pow_add, hsum]
      linear_combination -w j * u (n - j.val) * hp
    rw [← hprod'.tsum_sub su]
    apply tsum_congr
    intro n
    change radialDenominator n * (choquardOriginCoeff a (n + 1)).1 * s ^ n = _
    rw [(choquard_origin_coefficient_equations a n).1]
    dsimp only [u, w]
    ring
  · rw [h w hw, pow_two, radial_series_mul u u s su su]
    unfold radialSeries
    apply tsum_congr
    intro n
    change radialDenominator n * (choquardOriginCoeff a (n + 1)).2 * s ^ n = _
    rw [(choquard_origin_coefficient_equations a n).2]

end
end C19SchrodingerPoisson
