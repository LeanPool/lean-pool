/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Embedding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Chebyshev Polynomial Identities & Regime I Algebraic Lemmas

Purely algebraic, zero-tail lemmas powering Regime I:
- **Lemma 1 (Fejér–Riesz SOS)**: $w(t) = P_1(t^2/2 - 1)^2 + \frac{t^2(4-t^2)}{4} P_2(t^2/2 - 1)^2
\ge 0$ on $[-2, 2]$.
- **Closed-form integrals** $Z_w = \int_{-2}^2 w(t)\,dt$ and $I_w = \frac{1}{4}\int_{-2}^2 (2 -
|t|) w(t)\,dt$.
- **Lemma 2 (Exact Bivariate Chebyshev Factorization)**: exact rank-$K$ even/odd expansion of $w(x
- y)$.
- **Lemma 3 ($L^2$-Square $B$-Completion)**: elementary completion of the square without matrix
inversion.
- **Lemma 4 (Diagonally-Dominant Cholesky PSD Criterion & Rounding Budget)**: pure `sq_nonneg` PSD
criterion.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

/-! ### Chebyshev Polynomials of First and Second Kind -/

/-- Chebyshev polynomial of the first kind $T_n(x)$. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Chebyshev polynomial of the second kind $U_n(x)$. -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Shifted second-kind Chebyshev polynomial $U_{n-1}(x)$, with $U_{-1}(x) := 0$. -/
def chebU' : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => chebU n x

lemma continuous_chebT (n : ℕ) : Continuous (chebT n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_id
    | m + 2 =>
      have heq : chebT (m + 2) = fun x => 2 * x * chebT (m + 1) x - chebT m x := rfl
      rw [heq]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      fun_prop

lemma chebT_one (n : ℕ) : chebT n 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      change 2 * 1 * chebT (m + 1) 1 - chebT m 1 = 1
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

lemma chebT_neg (n : ℕ) (x : ℝ) : chebT n (-x) = (-1 : ℝ) ^ n * chebT n x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | m + 2 =>
      change 2 * (-x) * chebT (m + 1) (-x) - chebT m (-x) =
        (-1 : ℝ) ^ (m + 2) * (2 * x * chebT (m + 1) x - chebT m x)
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

lemma chebT_even_neg (k : ℕ) (x : ℝ) : chebT (2 * k) (-x) = chebT (2 * k) x := by
  rw [chebT_neg]
  simp [pow_mul]

lemma chebT_odd_neg (k : ℕ) (x : ℝ) : chebT (2 * k + 1) (-x) = -chebT (2 * k + 1) x := by
  rw [chebT_neg]
  simp [pow_succ, pow_mul]

lemma chebT_zero_even (k : ℕ) : chebT (2 * k) 0 = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp [chebT]
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, chebT, ih]
    ring

lemma chebT_zero_odd (k : ℕ) : chebT (2 * k + 1) 0 = 0 := by
  induction k with
  | zero => simp [chebT]
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h, chebT, ih]
    ring

lemma chebT_mul_chebT_le {a b : ℕ} (hba : b ≤ a) (x : ℝ) :
    2 * chebT a x * chebT b x = chebT (a + b) x + chebT (a - b) x := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    match b with
    | 0 => simp [chebT]; ring
    | 1 =>
      match a with
      | 0 => omega
      | m + 1 =>
        have h1 : m + 1 + 1 = m + 2 := by omega
        have h2 : m + 1 - 1 = m := by omega
        rw [h1, h2, chebT, chebT]
        ring
    | m + 2 =>
      have hm1 : m + 1 ≤ a := by omega
      have hm0 : m ≤ a := by omega
      have hrec : chebT (m + 2) x = 2 * x * chebT (m + 1) x - chebT m x := rfl
      have hstep1 := ih (m + 1) (by omega) hm1
      have hstep0 := ih m (by omega) hm0
      have hT1 : 2 * x * chebT (a + (m + 1)) x = chebT (a + (m + 2)) x + chebT (a + m) x := by
        have e1 : a + (m + 2) = (a + m) + 2 := by omega
        have e2 : a + (m + 1) = (a + m) + 1 := by omega
        rw [e1, e2, chebT]; ring
      have hT2 : 2 * x * chebT (a - (m + 1)) x = chebT (a - m) x + chebT (a - (m + 2)) x := by
        have e1 : a - m = (a - (m + 2)) + 2 := by omega
        have e2 : a - (m + 1) = (a - (m + 2)) + 1 := by omega
        rw [e1, e2, chebT]; ring
      rw [hrec]
      linear_combination (2 * x) * hstep1 - hstep0 + hT1 + hT2

lemma chebT_mul_chebT (a b : ℕ) (x : ℝ) :
    2 * chebT a x * chebT b x = chebT (a + b) x + chebT (Int.natAbs ((a : ℤ) - b)) x := by
  rcases le_total b a with h | h
  · have hnat : Int.natAbs ((a : ℤ) - b) = a - b := by omega
    rw [hnat]
    exact chebT_mul_chebT_le h x
  · have hnat : Int.natAbs ((a : ℤ) - b) = b - a := by omega
    rw [hnat, mul_assoc, mul_comm (chebT a x), ← mul_assoc, add_comm a b]
    exact chebT_mul_chebT_le h x

lemma chebT_double (d : ℕ) (t : ℝ) : chebT d (t ^ 2 / 2 - 1) = chebT (2 * d) (t / 2) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [chebT]
    | 1 => simp [chebT]; ring
    | m + 2 =>
      have hrec : chebT (m + 2) (t ^ 2 / 2 - 1) =
          2 * (t ^ 2 / 2 - 1) * chebT (m + 1) (t ^ 2 / 2 - 1) - chebT m (t ^ 2 / 2 - 1) := rfl
      rw [hrec, ih (m + 1) (by omega), ih m (by omega)]
      have hmul := chebT_mul_chebT_le (a := 2 * (m + 1)) (b := 2) (by omega) (t / 2)
      have e1 : 2 * (m + 1) + 2 = 2 * (m + 2) := by omega
      have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [e1, e2] at hmul
      have hT2 : chebT 2 (t / 2) = t ^ 2 / 2 - 1 := by simp [chebT]; ring
      rw [hT2] at hmul
      linarith

/-! ### Lemma 1: One-Line Fejér–Riesz / Lukács SOS Positivity -/

lemma chebT_and_chebU'_succ (n : ℕ) (u : ℝ) :
    chebT (n + 1) u = u * chebT n u - (1 - u ^ 2) * chebU' n u ∧
    chebU' (n + 1) u = chebT n u + u * chebU' n u := by
  induction n with
  | zero => simp [chebT, chebU', chebU]
  | succ m ih =>
    rcases ih with ⟨hT, hU⟩
    have hTrec : chebT (m + 2) u = 2 * u * chebT (m + 1) u - chebT m u := rfl
    have hUrec : chebU' (m + 2) u = 2 * u * chebU' (m + 1) u - chebU' m u := by
      cases m with
      | zero => simp [chebU', chebU]
      | succ k => rfl
    constructor
    · linear_combination hTrec + u * hT + (1 - u ^ 2) * hU
    · linear_combination hUrec - hT + u * hU

lemma chebT_mul_add_chebU'_mul (a b : ℕ) (u : ℝ) :
    chebT a u * chebT b u + (1 - u ^ 2) * chebU' a u * chebU' b u =
      chebT (Int.natAbs ((a : ℤ) - b)) u := by
  induction a generalizing b with
  | zero =>
    have hnat : Int.natAbs (((0 : ℕ) : ℤ) - (b : ℤ)) = b := by omega
    rw [hnat]
    simp [chebT, chebU']
  | succ a ih =>
    cases b with
    | zero =>
      have hnat : Int.natAbs (((a + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = a + 1 := by omega
      rw [hnat]
      simp [chebT, chebU']
    | succ b =>
      have hnat : Int.natAbs (((a + 1 : ℕ) : ℤ) - (b + 1 : ℕ)) = Int.natAbs ((a : ℤ) - b) := by
        omega
      rw [hnat, ← ih b]
      obtain ⟨hTa, hUa⟩ := chebT_and_chebU'_succ a u
      obtain ⟨hTb, hUb⟩ := chebT_and_chebU'_succ b u
      rw [hTa, hUa, hTb, hUb]
      ring

/-- Autocorrelation coefficients $a_d$ of a polynomial factor $q_0, \dots, q_K$. -/
def autocorr (K : ℕ) (q : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then ∑ m ∈ Finset.range (K + 1), (q m) ^ 2
  else 2 * ∑ m ∈ Finset.range (K + 1 - d), q m * q (m + d)

/-- Even degree-$2K$ Chebyshev polynomial weight $w(t) = \sum_{d=0}^K a_d T_{2d}(t/2)$. -/
noncomputable def weightPoly (K : ℕ) (q : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (K + 1), autocorr K q d * chebT (2 * d) (t / 2)

lemma continuous_weightPoly (K : ℕ) (q : ℕ → ℝ) : Continuous (weightPoly K q) := by
  unfold weightPoly
  have hT : ∀ d, Continuous (fun t : ℝ => chebT (2 * d) (t / 2)) :=
    fun d => (continuous_chebT (2 * d)).comp (continuous_id.div_const 2)
  fun_prop

lemma weightPoly_even (K : ℕ) (q : ℕ → ℝ) (t : ℝ) :
    weightPoly K q (-t) = weightPoly K q t := by
  unfold weightPoly
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [neg_div, chebT_even_neg]

/-- **Lemma 1 (Fejér–Riesz SOS Identity)**: exact sum-of-squares representation of $w(t)$. -/
theorem weightPoly_eq_sos (K : ℕ) (q : ℕ → ℝ) (t : ℝ) :
    weightPoly K q t =
      (∑ m ∈ Finset.range (K + 1), q m * chebT m (t ^ 2 / 2 - 1)) ^ 2 +
      (t ^ 2 * (4 - t ^ 2) / 4) *
        (∑ m ∈ Finset.range (K + 1), q m * chebU' m (t ^ 2 / 2 - 1)) ^ 2 := by
  set u := t ^ 2 / 2 - 1
  have hu : 1 - u ^ 2 = t ^ 2 * (4 - t ^ 2) / 4 := by dsimp only [u]; ring
  rw [← hu]
  have hsq1 : (∑ m ∈ Finset.range (K + 1), q m * chebT m u) ^ 2 =
      ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
        q a * q b * (chebT a u * chebT b u) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hsq2 : (1 - u ^ 2) * (∑ m ∈ Finset.range (K + 1), q m * chebU' m u) ^ 2 =
      ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1),
        q a * q b * ((1 - u ^ 2) * chebU' a u * chebU' b u) := by
    rw [sq (∑ m ∈ Finset.range (K + 1), q m * chebU' m u), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsq1, hsq2, ← Finset.sum_add_distrib]
  have hcombine : ∀ a ∈ Finset.range (K + 1),
      (∑ b ∈ Finset.range (K + 1), q a * q b * (chebT a u * chebT b u)) +
      (∑ b ∈ Finset.range (K + 1), q a * q b * ((1 - u ^ 2) * chebU' a u * chebU' b u)) =
      ∑ b ∈ Finset.range (K + 1), q a * q b * chebT (Int.natAbs ((a : ℤ) - b)) u := by
    intro a _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_add, chebT_mul_add_chebU'_mul]
  rw [Finset.sum_congr rfl hcombine]
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (K + 1))
    (g := fun p : ℕ × ℕ => Int.natAbs ((p.1 : ℤ) - p.2))]
  · unfold weightPoly
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [← chebT_double d t]
    have hcongr : ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
        (fun p => Int.natAbs ((p.1 : ℤ) - p.2) = d),
        q p.1 * q p.2 * chebT (Int.natAbs ((p.1 : ℤ) - p.2)) u =
        (∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
          (fun p => Int.natAbs ((p.1 : ℤ) - p.2) = d), q p.1 * q p.2) * chebT d u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr]
    congr 1
    unfold autocorr
    split_ifs with hd0
    · subst hd0
      refine Finset.sum_bij (fun m _ => (m, m)) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm ⊢
        exact ⟨⟨hm, hm⟩, by omega⟩
      · intro m1 _ m2 _ h; exact (Prod.mk.inj h).1
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact ⟨a, Finset.mem_range.mpr hab.1.1, Prod.ext rfl (by omega)⟩
      · intro m _; ring
    · let S1 := (Finset.range (K + 1 - d)).image (fun m => (m, m + d))
      let S2 := (Finset.range (K + 1 - d)).image (fun m => (m + d, m))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S1, S2, Finset.mem_image, Finset.mem_range] at hp1 hp2
        rcases hp1 with ⟨m1, _, rfl⟩
        rcases hp2 with ⟨m2, _, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        omega
      have hfib : (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
          (fun p => Int.natAbs ((p.1 : ℤ) - p.2) = d) = S1 ∪ S2 := by
        ext ⟨a, b⟩
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          rcases le_or_gt a b with hle | hgt
          · left; exact ⟨a, by omega, rfl, by omega⟩
          · right; exact ⟨b, by omega, by omega, rfl⟩
        · rintro (⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hfib, Finset.sum_union hdisj]
      have hs1 : ∑ p ∈ S1, q p.1 * q p.2 = ∑ m ∈ Finset.range (K + 1 - d), q m * q (m + d) := by
        rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
      have hs2 : ∑ p ∈ S2, q p.1 * q p.2 = ∑ m ∈ Finset.range (K + 1 - d), q m * q (m + d) := by
        rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
        refine Finset.sum_congr rfl fun m _ => mul_comm _ _
      rw [hs1, hs2]
      ring
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega

theorem weightPoly_nonneg (K : ℕ) (q : ℕ → ℝ) {t : ℝ} (ht : |t| ≤ 2) :
    0 ≤ weightPoly K q t := by
  rw [weightPoly_eq_sos]
  have h1 : 0 ≤ t ^ 2 * (4 - t ^ 2) / 4 := by
    have hlo : -2 ≤ t := (abs_le.mp ht).1
    have hhi : t ≤ 2 := (abs_le.mp ht).2
    have hsq : t ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg t]
  positivity

/-! ### Derivatives & Exact Closed-Form Integrals of `chebT` -/

lemma chebU'_sub_eq_two_chebT (n : ℕ) (x : ℝ) :
    chebU' (n + 2) x - chebU' n x = 2 * chebT (n + 1) x := by
  obtain ⟨hT, hU⟩ := chebT_and_chebU'_succ n x
  have hUrec : chebU' (n + 2) x = 2 * x * chebU' (n + 1) x - chebU' n x := by
    cases n with
    | zero => simp [chebU', chebU]
    | succ k => rfl
  linear_combination hUrec + 2 * x * hU - 2 * hT

lemma hasDerivAt_chebT (n : ℕ) (x : ℝ) : HasDerivAt (chebT n) ((n : ℝ) * chebU' n x) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simpa [chebT, chebU'] using hasDerivAt_const x (1 : ℝ)
    | 1 =>
      simpa [chebT, chebU', chebU] using hasDerivAt_id' x
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hmul : HasDerivAt (fun x => 2 * x * chebT (m + 1) x)
          (2 * chebT (m + 1) x + 2 * x * (((m + 1 : ℕ) : ℝ) * chebU' (m + 1) x)) x := by
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
        exact h2x.fun_mul h1
      have hsub := hmul.fun_sub h0
      have hUrec : chebU' (m + 2) x = 2 * x * chebU' (m + 1) x - chebU' m x := by
        cases m with
        | zero => simp [chebU', chebU]
        | succ k => rfl
      have hdiff := chebU'_sub_eq_two_chebT m x
      have hval : 2 * chebT (m + 1) x + 2 * x * (((m + 1 : ℕ) : ℝ) * chebU' (m + 1) x) -
          (m : ℝ) * chebU' m x = (((m + 2 : ℕ) : ℝ) * chebU' (m + 2) x) := by
        push_cast
        linear_combination -hdiff - ((m : ℝ) + 1) * hUrec
      rw [hval] at hsub
      exact hsub

/-- Exact Chebyshev antiderivative $F_n(x)$ satisfying $F_n'(x) = T_n(x)$. -/
noncomputable def chebAntideriv : ℕ → ℝ → ℝ
  | 0, x => x
  | 1, x => x ^ 2 / 2
  | n + 2, x => (chebT (n + 3) x / ((n + 3 : ℕ) : ℝ) - chebT (n + 1) x / ((n + 1 : ℕ) : ℝ)) / 2

lemma hasDerivAt_chebAntideriv (n : ℕ) (x : ℝ) : HasDerivAt (chebAntideriv n) (chebT n x) x := by
  match n with
  | 0 => exact hasDerivAt_id' x
  | 1 =>
    have h := ((hasDerivAt_id' x).fun_pow 2).div_const (2 : ℝ)
    have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 = chebT 1 x := by simp [chebT]
    rwa [hval] at h
  | m + 2 =>
    unfold chebAntideriv
    have h3 := (hasDerivAt_chebT (m + 3) x).div_const ((m + 3 : ℕ) : ℝ)
    have h1 := (hasDerivAt_chebT (m + 1) x).div_const ((m + 1 : ℕ) : ℝ)
    have h := (h3.fun_sub h1).div_const (2 : ℝ)
    have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff := chebU'_sub_eq_two_chebT (m + 1) x
    have hval : (((m + 3 : ℕ) : ℝ) * chebU' (m + 3) x / ((m + 3 : ℕ) : ℝ) -
        ((m + 1 : ℕ) : ℝ) * chebU' (m + 1) x / ((m + 1 : ℕ) : ℝ)) / 2 = chebT (m + 2) x := by
      rw [mul_div_cancel_left₀ _ hm3, mul_div_cancel_left₀ _ hm1, hdiff]
      ring
    rwa [hval] at h

lemma integral_chebT (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, chebT n x = chebAntideriv n b - chebAntideriv n a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_chebAntideriv n x)
    ((continuous_chebT n).intervalIntegrable a b)

lemma integral_chebT_even_zero_one (d : ℕ) :
    ∫ s in (0 : ℝ)..1, chebT (2 * d) s = 1 / (1 - 4 * (d : ℝ) ^ 2) := by
  rw [integral_chebT]
  cases d with
  | zero => simp [chebAntideriv]
  | succ k =>
    have heq : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [heq, chebAntideriv, chebAntideriv, chebT_one, chebT_one]
    have h0a : chebT (2 * k + 3) 0 = 0 := chebT_zero_odd (k + 1)
    have h0b : chebT (2 * k + 1) 0 = 0 := chebT_zero_odd k
    rw [h0a, h0b]
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : 1 - 4 * ((k : ℝ) + 1) ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring

lemma integral_chebT_even_half (d : ℕ) :
    ∫ t in (-2 : ℝ)..2, chebT (2 * d) (t / 2) = 4 / (1 - 4 * (d : ℝ) ^ 2) := by
  have hcomp := intervalIntegral.integral_comp_div (f := chebT (2 * d)) (a := (-2 : ℝ)) (b := 2)
    (c := (2 : ℝ)) (by norm_num)
  rw [show (-2 : ℝ) / 2 = -1 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at hcomp
  rw [hcomp]
  have hsplit : ∫ x in (-1 : ℝ)..1, chebT (2 * d) x =
      (∫ x in (-1 : ℝ)..0, chebT (2 * d) x) + ∫ x in (0 : ℝ)..1, chebT (2 * d) x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_chebT _).intervalIntegrable _ _)
      ((continuous_chebT _).intervalIntegrable _ _)).symm
  have hneg : ∫ x in (-1 : ℝ)..0, chebT (2 * d) x = ∫ x in (0 : ℝ)..1, chebT (2 * d) x := by
    have h := intervalIntegral.integral_comp_neg (f := chebT (2 * d)) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => chebT_even_neg d x
  rw [hsplit, hneg, integral_chebT_even_zero_one]
  ring

/-- Closed-form tent-weighted Chebyshev integral $J_d = \frac{1}{4}\int_{-2}^2 (2 - |t|)
T_{2d}(t/2)\,dt$. -/
noncomputable def chebJ : ℕ → ℝ
  | 0 => 1
  | 1 => -2 / 3
  | d => 2 / (1 - 4 * (d : ℝ) ^ 2) + (1 + (-1 : ℝ) ^ d) / (2 * ((d : ℝ) ^ 2 - 1))

lemma integral_chebT_odd_zero_one (k : ℕ) :
    ∫ s in (0 : ℝ)..1, chebT (2 * k + 1) s =
      if k = 0 then 1 / 2
      else (1 - (-1 : ℝ) ^ (k + 1)) / (4 * ((k : ℝ) + 1)) - (1 - (-1 : ℝ) ^ k) / (4 * (k : ℝ)) := by
  rw [integral_chebT]
  cases k with
  | zero => simp [chebAntideriv]
  | succ m =>
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [heq, chebAntideriv, chebAntideriv, chebT_one, chebT_one]
    have h0a : chebT (2 * m + 1 + 3) 0 = (-1 : ℝ) ^ (m + 2) := chebT_zero_even (m + 2)
    have h0b : chebT (2 * m + 1 + 1) 0 = (-1 : ℝ) ^ (m + 1) := chebT_zero_even (m + 1)
    rw [h0a, h0b]
    push_cast
    have h1 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
    have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring

lemma integral_tent_chebT_even_half (d : ℕ) :
    (1 / 4 : ℝ) * ∫ t in (-2 : ℝ)..2, (2 - |t|) * chebT (2 * d) (t / 2) = chebJ d := by
  have hc : Continuous (fun t : ℝ => (2 - |t|) * chebT (2 * d) (t / 2)) := by
    have hT := (continuous_chebT (2 * d)).comp (continuous_id.div_const 2)
    fun_prop
  have hsplit : ∫ t in (-2 : ℝ)..2, (2 - |t|) * chebT (2 * d) (t / 2) =
      (∫ t in (-2 : ℝ)..0, (2 - |t|) * chebT (2 * d) (t / 2)) +
      ∫ t in (0 : ℝ)..2, (2 - |t|) * chebT (2 * d) (t / 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have hneg : ∫ t in (-2 : ℝ)..0, (2 - |t|) * chebT (2 * d) (t / 2) =
      ∫ t in (0 : ℝ)..2, (2 - |t|) * chebT (2 * d) (t / 2) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun t => (2 - |t|) * chebT (2 * d) (t / 2)) (a := (0 : ℝ)) (b := 2)
    simp only [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [abs_neg, neg_div, chebT_even_neg]
  have hpos : ∫ t in (0 : ℝ)..2, (2 - |t|) * chebT (2 * d) (t / 2) =
      ∫ t in (0 : ℝ)..2, (2 - t) * chebT (2 * d) (t / 2) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    rw [abs_of_nonneg ht.1]
  have hsub : ∫ t in (0 : ℝ)..2, (2 - t) * chebT (2 * d) (t / 2) =
      4 * ∫ s in (0 : ℝ)..1, (1 - s) * chebT (2 * d) s := by
    have h := intervalIntegral.integral_comp_div
      (f := fun s => (2 - 2 * s) * chebT (2 * d) s) (a := (0 : ℝ)) (b := 2)
      (c := (2 : ℝ)) (by norm_num)
    rw [show (0 : ℝ) / 2 = 0 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at h
    have heq : (fun t => (2 - 2 * (t / 2)) * chebT (2 * d) (t / 2)) =
        fun t => (2 - t) * chebT (2 * d) (t / 2) := by ext t; ring
    rw [heq] at h
    rw [h]
    have heq2 : (fun s => (2 - 2 * s) * chebT (2 * d) s) =
        fun s => 2 * ((1 - s) * chebT (2 * d) s) := by ext s; ring
    rw [heq2, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit, hneg, hpos, hsub]
  have hlin : ∫ s in (0 : ℝ)..1, (1 - s) * chebT (2 * d) s =
      (∫ s in (0 : ℝ)..1, chebT (2 * d) s) - ∫ s in (0 : ℝ)..1, s * chebT (2 * d) s := by
    have heq : (fun s => (1 - s) * chebT (2 * d) s) =
        fun s => chebT (2 * d) s - s * chebT (2 * d) s := by ext s; ring
    have hT := continuous_chebT (2 * d)
    have hc2 : Continuous (fun s => s * chebT (2 * d) s) := by fun_prop
    rw [heq, intervalIntegral.integral_sub (hT.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [hlin, integral_chebT_even_zero_one]
  match d with
  | 0 =>
    simp only [chebT, mul_one, integral_id, chebJ]
    norm_num
  | 1 =>
    have hmul : (fun s => s * chebT 2 s) = fun s => (chebT 3 s + chebT 1 s) / 2 := by
      ext s
      have := chebT_mul_chebT_le (a := 2) (b := 1) (by omega) s
      simp only [chebT] at this ⊢
      linarith
    rw [hmul, intervalIntegral.integral_div, intervalIntegral.integral_add
      ((continuous_chebT 3).intervalIntegrable _ _)
      ((continuous_chebT 1).intervalIntegrable _ _),
      integral_chebT_odd_zero_one 1, integral_chebT_odd_zero_one 0]
    simp [chebJ]
    norm_num
  | k + 2 =>
    have hmul : (fun s => s * chebT (2 * (k + 2)) s) =
        fun s => (chebT (2 * (k + 2) + 1) s + chebT (2 * (k + 1) + 1) s) / 2 := by
      ext s
      have h := chebT_mul_chebT_le (a := 2 * (k + 2)) (b := 1) (by omega) s
      have e1 : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
      rw [e1] at h
      simp only [chebT] at h
      linarith
    rw [hmul, intervalIntegral.integral_div, intervalIntegral.integral_add
      ((continuous_chebT _).intervalIntegrable _ _)
      ((continuous_chebT _).intervalIntegrable _ _),
      integral_chebT_odd_zero_one (k + 2), integral_chebT_odd_zero_one (k + 1)]
    have hne1 : k + 2 ≠ 0 := by omega
    have hne2 : k + 1 ≠ 0 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    unfold chebJ
    have hp1 : (-1 : ℝ) ^ (k + 2 + 1) = -((-1 : ℝ) ^ (k + 2)) := by rw [pow_succ]; ring
    have hp2 : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ (k + 2) := rfl
    have hp3 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ (k + 2)) := by
      have : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ (k + 1) * (-1) := pow_succ _ _
      linarith
    rw [hp1, hp2, hp3]
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have d1 : ((k : ℝ) + 2 + 1) ≠ 0 := by positivity
    have d2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have d3 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have d4 : (((k : ℝ) + 2) ^ 2 - 1) ≠ 0 := by nlinarith
    have d5 : (1 - 4 * ((k : ℝ) + 2) ^ 2) ≠ 0 := by nlinarith
    field_simp
    ring

/-! ### Lemma 2: Exact Rank-$K$ Chebyshev Bilinear Operator -/

/-- Multiplication by $x$ in the Chebyshev basis $\{T_j(x)\}$:
if $c_j = 0$ for $j \ge M$, then $\sum_{j=0}^M (\text{shiftCheb } c\,j) T_j(x) = x \sum_{j=0}^{M-1}
c_j T_j(x)$. -/
noncomputable def shiftCheb (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 1 / 2
  | 1 => c 0 + c 2 / 2
  | j + 2 => (c (j + 1) + c (j + 3)) / 2

lemma sum_shiftCheb {M : ℕ} (c : ℕ → ℝ) (hsupp : ∀ j, M ≤ j → c j = 0) (x : ℝ) :
    ∑ j ∈ Finset.range (M + 1), shiftCheb c j * chebT j x =
      x * ∑ j ∈ Finset.range M, c j * chebT j x := by
  have hxT : ∀ j, x * chebT j x = if j = 0 then chebT 1 x else (chebT (j + 1) x + chebT (j - 1) x)
    / 2 := by
    intro j
    cases j with
    | zero => simp [chebT]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
      linarith
  rw [Finset.mul_sum]
  have hrhs : ∑ j ∈ Finset.range M, x * (c j * chebT j x) =
      ∑ j ∈ Finset.range M, c j * (x * chebT j x) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]
  cases M with
  | zero =>
    simp [shiftCheb, hsupp 1 (by omega)]
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_range_succ, shiftCheb, chebT, hsupp 1 (by omega), hsupp 2 (by omega)]
    | succ k =>
      have hup : ∀ j ∈ Finset.range (k + 2),
          c j * (x * chebT j x) =
            (if j = 0 then c 0 * chebT 1 x else (c j / 2) * chebT (j + 1) x + (c j / 2) * chebT (j
              - 1) x) := by
        intro j _
        rw [hxT j]
        split_ifs with hj0
        · subst hj0; ring
        · ring
      rw [Finset.sum_congr rfl hup]
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.sum_add_distrib]
      have hs1 : ∑ i ∈ Finset.range (k + 1), c (i + 1) / 2 * chebT (i + 2) x =
          ∑ j ∈ Finset.range (k + 3), (if 2 ≤ j then c (j - 1) / 2 * chebT j x else 0) := by
        rw [Finset.sum_range_succ' _ (k + 2), Finset.sum_range_succ' _ (k + 1)]
        simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hge : 2 ≤ i + 1 + 1 := by omega
        have hsub : i + 1 + 1 - 1 = i + 1 := by omega
        simp only [hge, ↓reduceIte, hsub]
      have hs2 : ∑ i ∈ Finset.range (k + 1), c (i + 1) / 2 * chebT i x =
          ∑ j ∈ Finset.range (k + 3), (if j ≤ k then c (j + 1) / 2 * chebT j x else 0) := by
        rw [Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ _ (k + 1)]
        simp only [show ¬(k + 2 ≤ k) by omega, show ¬(k + 1 ≤ k) by omega, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [show i ≤ k by omega, ↓reduceIte]
      have hs0 : c 0 * chebT 1 x = ∑ j ∈ Finset.range (k + 3), (if j = 1 then c 0 * chebT j x else
        0) := by
        rw [Finset.sum_ite_eq' _ 1]
        simp [Finset.mem_range]
      rw [hs1, hs2, hs0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      match j with
      | 0 => simp [shiftCheb]
      | 1 =>
        simp only [shiftCheb, show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add]
        by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceIte]; ring
        · simp only [hk, ↓reduceIte, hsupp 2 (by omega)]; ring
      | r + 2 =>
        have h2 : 2 ≤ r + 2 := by omega
        have hne1 : r + 2 ≠ 1 := by omega
        have hsub : r + 2 - 1 = r + 1 := by omega
        simp only [shiftCheb, h2, ↓reduceIte, hne1, add_zero, hsub]
        by_cases hr : r + 2 ≤ k
        · simp only [hr, ↓reduceIte]; ring
        · simp only [hr, ↓reduceIte, hsupp (r + 3) (by omega)]; ring

/-- Evaluate a bivariate Chebyshev expansion $\sum_{j,l < M} C(j,l) T_j(x) T_l(y)$. -/
def evalBilin (M : ℕ) (C : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, C j l * chebT j x * chebT l y

/-- Multiplication by $(x - y)$ in the bivariate Chebyshev basis $\{T_j(x) T_l(y)\}$. -/
noncomputable def mulXY (C : ℕ → ℕ → ℝ) (j l : ℕ) : ℝ :=
  shiftCheb (fun i => C i l) j - shiftCheb (fun i => C j i) l

lemma evalBilin_mulXY {M : ℕ} (C : ℕ → ℕ → ℝ)
    (hsupp : ∀ j l, M ≤ j ∨ M ≤ l → C j l = 0) (x y : ℝ) :
    evalBilin (M + 1) (mulXY C) x y = (x - y) * evalBilin M C x y := by
  unfold evalBilin mulXY
  have hsplit : ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
      (shiftCheb (fun i => C i l) j - shiftCheb (fun i => C j i) l) * chebT j x * chebT l y =
      (∑ l ∈ Finset.range (M + 1), (∑ j ∈ Finset.range (M + 1), shiftCheb (fun i => C i l) j *
        chebT j x) * chebT l y) -
      (∑ j ∈ Finset.range (M + 1), chebT j x * (∑ l ∈ Finset.range (M + 1), shiftCheb (fun i => C j
        i) l * chebT l y)) := by
    have h1 : ∀ j, ∑ l ∈ Finset.range (M + 1),
        (shiftCheb (fun i => C i l) j - shiftCheb (fun i => C j i) l) * chebT j x * chebT l y =
        (∑ l ∈ Finset.range (M + 1), shiftCheb (fun i => C i l) j * chebT j x * chebT l y) -
        (∑ l ∈ Finset.range (M + 1), shiftCheb (fun i => C j i) l * chebT j x * chebT l y) := by
      intro j
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsplit]
  have hX : ∑ l ∈ Finset.range (M + 1),
      (∑ j ∈ Finset.range (M + 1), shiftCheb (fun i => C i l) j * chebT j x) * chebT l y =
      x * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, C j l * chebT j x * chebT l y := by
    have hinner : ∀ l, ∑ j ∈ Finset.range (M + 1), shiftCheb (fun i => C i l) j * chebT j x =
        x * ∑ j ∈ Finset.range M, C j l * chebT j x := fun l =>
      sum_shiftCheb (fun i => C i l) (fun i hi => hsupp i l (Or.inl hi)) x
    simp_rw [hinner]
    rw [Finset.sum_range_succ]
    have hlast : ∑ j ∈ Finset.range M, C j M * chebT j x = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hsupp j M (Or.inr le_rfl), zero_mul]
    rw [hlast, mul_zero, zero_mul, add_zero]
    have hpush : ∑ l ∈ Finset.range M, (x * ∑ j ∈ Finset.range M, C j l * chebT j x) * chebT l y =
        ∑ l ∈ Finset.range M, ∑ j ∈ Finset.range M, x * (C j l * chebT j x * chebT l y) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hpush, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hY : ∑ j ∈ Finset.range (M + 1),
      chebT j x * (∑ l ∈ Finset.range (M + 1), shiftCheb (fun i => C j i) l * chebT l y) =
      y * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, C j l * chebT j x * chebT l y := by
    have hinner : ∀ j, ∑ l ∈ Finset.range (M + 1), shiftCheb (fun i => C j i) l * chebT l y =
        y * ∑ l ∈ Finset.range M, C j l * chebT l y := fun j =>
      sum_shiftCheb (fun i => C j i) (fun i hi => hsupp j i (Or.inr hi)) y
    simp_rw [hinner]
    rw [Finset.sum_range_succ]
    have hlast : ∑ l ∈ Finset.range M, C M l * chebT l y = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hsupp M l (Or.inl le_rfl), zero_mul]
    rw [hlast, mul_zero, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hX, hY]
  ring

/-- Recursive exact rational matrix $C^{(m)}_{j,l}$ satisfying
$T_m((x - y)/2) = \sum_{j,l \le m} C^{(m)}_{j,l} T_j(x) T_l(y)$. -/
noncomputable def chebBilinMat : ℕ → ℕ → ℕ → ℝ
  | 0, j, l => if j = 0 ∧ l = 0 then 1 else 0
  | 1, j, l => if j = 1 ∧ l = 0 then 1 / 2 else if j = 0 ∧ l = 1 then -(1 / 2) else 0
  | m + 2, j, l => mulXY (chebBilinMat (m + 1)) j l - chebBilinMat m j l

lemma chebBilinMat_supp (m j l : ℕ) (h : m < j + l) : chebBilinMat m j l = 0 := by
  induction m using Nat.strongRecOn generalizing j l with
  | ind m ih =>
    match m with
    | 0 =>
      unfold chebBilinMat
      split_ifs with h0
      · omega
      · rfl
    | 1 =>
      unfold chebBilinMat
      split_ifs with h1 h2
      · omega
      · omega
      · rfl
    | r + 2 =>
      have hdef : chebBilinMat (r + 2) j l =
          mulXY (chebBilinMat (r + 1)) j l - chebBilinMat r j l := rfl
      rw [hdef]
      unfold mulXY
      have h0 : chebBilinMat r j l = 0 := ih r (by omega) j l (by omega)
      have hX : shiftCheb (fun i => chebBilinMat (r + 1) i l) j = 0 := by
        match j with
        | 0 => simp [shiftCheb, ih (r + 1) (by omega) 1 l (by omega)]
        | 1 => simp [shiftCheb, ih (r + 1) (by omega) 0 l (by omega), ih (r + 1) (by omega) 2 l (by
            omega)]
        | j' + 2 => simp [shiftCheb, ih (r + 1) (by omega) (j' + 1) l (by omega), ih (r + 1) (by
            omega) (j' + 3) l (by omega)]
      have hY : shiftCheb (fun i => chebBilinMat (r + 1) j i) l = 0 := by
        match l with
        | 0 => simp [shiftCheb, ih (r + 1) (by omega) j 1 (by omega)]
        | 1 => simp [shiftCheb, ih (r + 1) (by omega) j 0 (by omega), ih (r + 1) (by omega) j 2 (by
            omega)]
        | l' + 2 => simp [shiftCheb, ih (r + 1) (by omega) j (l' + 1) (by omega), ih (r + 1) (by
            omega) j (l' + 3) (by omega)]
      rw [hX, hY, h0]
      ring

lemma chebBilinMat_parity (m j l : ℕ) (h : (j + l) % 2 ≠ m % 2) : chebBilinMat m j l = 0 := by
  induction m using Nat.strongRecOn generalizing j l with
  | ind m ih =>
    match m with
    | 0 =>
      unfold chebBilinMat
      split_ifs with h0
      · omega
      · rfl
    | 1 =>
      unfold chebBilinMat
      split_ifs with h1 h2
      · omega
      · omega
      · rfl
    | r + 2 =>
      have hdef : chebBilinMat (r + 2) j l =
          mulXY (chebBilinMat (r + 1)) j l - chebBilinMat r j l := rfl
      rw [hdef]
      unfold mulXY
      have h0 : chebBilinMat r j l = 0 := ih r (by omega) j l (by omega)
      have hX : shiftCheb (fun i => chebBilinMat (r + 1) i l) j = 0 := by
        match j with
        | 0 => simp [shiftCheb, ih (r + 1) (by omega) 1 l (by omega)]
        | 1 => simp [shiftCheb, ih (r + 1) (by omega) 0 l (by omega), ih (r + 1) (by omega) 2 l (by
            omega)]
        | j' + 2 => simp [shiftCheb, ih (r + 1) (by omega) (j' + 1) l (by omega), ih (r + 1) (by
            omega) (j' + 3) l (by omega)]
      have hY : shiftCheb (fun i => chebBilinMat (r + 1) j i) l = 0 := by
        match l with
        | 0 => simp [shiftCheb, ih (r + 1) (by omega) j 1 (by omega)]
        | 1 => simp [shiftCheb, ih (r + 1) (by omega) j 0 (by omega), ih (r + 1) (by omega) j 2 (by
            omega)]
        | l' + 2 => simp [shiftCheb, ih (r + 1) (by omega) j (l' + 1) (by omega), ih (r + 1) (by
            omega) j (l' + 3) (by omega)]
      rw [hX, hY, h0]
      ring

lemma evalBilin_chebBilinMat_eq {m M : ℕ} (hM : m < M) (x y : ℝ) :
    evalBilin M (chebBilinMat m) x y = chebT m ((x - y) / 2) := by
  have hext : ∀ N, m < N → evalBilin N (chebBilinMat m) x y = evalBilin (m + 1) (chebBilinMat m) x
    y := by
    intro N hN
    unfold evalBilin
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N))]
      intro l _ hl
      rw [Finset.mem_range] at hl
      rw [chebBilinMat_supp m j l (by omega), zero_mul, zero_mul]
    · intro j _ hj
      rw [Finset.mem_range] at hj
      exact Finset.sum_eq_zero fun l _ => by rw [chebBilinMat_supp m j l (by omega), zero_mul,
        zero_mul]
  rw [hext M hM]
  clear hM hext M
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [evalBilin, chebBilinMat, chebT]
    | 1 =>
      simp only [evalBilin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        chebBilinMat, chebT]
      norm_num
      ring
    | r + 2 =>
      have hsub : evalBilin (r + 3) (chebBilinMat (r + 2)) x y =
          evalBilin (r + 3) (mulXY (chebBilinMat (r + 1))) x y -
          evalBilin (r + 3) (chebBilinMat r) x y := by
        have hdef : ∀ j l, chebBilinMat (r + 2) j l =
            mulXY (chebBilinMat (r + 1)) j l - chebBilinMat r j l := fun _ _ => rfl
        unfold evalBilin
        simp_rw [hdef]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsub]
      have hsupp1 : ∀ j l, r + 2 ≤ j ∨ r + 2 ≤ l → chebBilinMat (r + 1) j l = 0 :=
        fun j l h => chebBilinMat_supp (r + 1) j l (by omega)
      rw [evalBilin_mulXY (chebBilinMat (r + 1)) hsupp1]
      have hdrop : evalBilin (r + 3) (chebBilinMat r) x y = evalBilin (r + 1) (chebBilinMat r) x
        y := by
        unfold evalBilin
        rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ r + 3))]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ r + 3))]
          intro l _ hl; rw [Finset.mem_range] at hl
          rw [chebBilinMat_supp r j l (by omega), zero_mul, zero_mul]
        · intro j _ hj; rw [Finset.mem_range] at hj
          exact Finset.sum_eq_zero fun l _ => by rw [chebBilinMat_supp r j l (by omega), zero_mul,
            zero_mul]
      rw [hdrop, ih (r + 1) (by omega), ih r (by omega), chebT]
      ring

/-- Even-even and odd-odd Chebyshev kernel matrices $D_e, D_o$ for $w(x - y)$. -/
noncomputable def kernelDe (K : ℕ) (q : ℕ → ℝ) (j l : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (K + 1), autocorr K q d * chebBilinMat (2 * d) (2 * j) (2 * l)

/-- The odd-odd coefficient block of the bivariate Chebyshev kernel. -/
noncomputable def kernelDo (K : ℕ) (q : ℕ → ℝ) (j l : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (K + 1), autocorr K q d * chebBilinMat (2 * d) (2 * j + 1) (2 * l + 1)

/-- **Lemma 2 (Exact Rank-$K$ Even/Odd Chebyshev Factorization — Zero Tail!)**:
$w(x - y) = \sum_{j,l=0}^K D_e[j,l] T_{2j}(x) T_{2l}(y) + \sum_{j,l=0}^{K-1} D_o[j,l] T_{2j+1}(x)
T_{2l+1}(y)$. -/
theorem weightPoly_sub_eq_bilinear (K : ℕ) (q : ℕ → ℝ) (x y : ℝ) :
    weightPoly K q (x - y) =
      (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        kernelDe K q j l * chebT (2 * j) x * chebT (2 * l) y) +
      (∑ j ∈ Finset.range K, ∑ l ∈ Finset.range K,
        kernelDo K q j l * chebT (2 * j + 1) x * chebT (2 * l + 1) y) := by
  unfold weightPoly kernelDe kernelDo
  have hexp : ∀ d ∈ Finset.range (K + 1),
      autocorr K q d * chebT (2 * d) ((x - y) / 2) =
      ∑ j ∈ Finset.range (2 * K + 1), ∑ l ∈ Finset.range (2 * K + 1),
        (autocorr K q d * chebBilinMat (2 * d) j l) * chebT j x * chebT l y := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [← evalBilin_chebBilinMat_eq (M := 2 * K + 1) (by omega), evalBilin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ j ∈ Finset.range (2 * K + 1),
      ∑ d ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (2 * K + 1),
        autocorr K q d * chebBilinMat (2 * d) j l * chebT j x * chebT l y =
      ∑ l ∈ Finset.range (2 * K + 1),
        (∑ d ∈ Finset.range (K + 1), autocorr K q d * chebBilinMat (2 * d) j l) * chebT j x * chebT
          l y := by
    intro j _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl hswap]
  let D : ℕ → ℕ → ℝ := fun j l => ∑ d ∈ Finset.range (K + 1), autocorr K q d * chebBilinMat (2 * d)
    j l
  have hD_parity : ∀ j l, (j + l) % 2 = 1 → D j l = 0 := by
    intro j l hpar
    exact Finset.sum_eq_zero fun d _ => by
      rw [chebBilinMat_parity (2 * d) j l (by omega), mul_zero]
  have hsplit_range : ∀ f : ℕ → ℝ,
      ∑ n ∈ Finset.range (2 * K + 1), f n =
      (∑ j ∈ Finset.range (K + 1), f (2 * j)) + (∑ j ∈ Finset.range K, f (2 * j + 1)) := by
    intro f
    clear hD_parity D hswap hexp
    induction K with
    | zero => simp
    | succ m ih =>
      have e : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by omega
      have e2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, e2,
        Finset.sum_range_succ (fun j => f (2 * j)) (m + 1),
        Finset.sum_range_succ (fun j => f (2 * j + 1)) m]
      ring
  change ∑ j ∈ Finset.range (2 * K + 1), ∑ l ∈ Finset.range (2 * K + 1),
      D j l * chebT j x * chebT l y = _
  rw [hsplit_range]
  simp_rw [hsplit_range]
  have hzero_eo : ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range K,
      D (2 * j) (2 * l + 1) * chebT (2 * j) x * chebT (2 * l + 1) y = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
      rw [hD_parity (2 * j) (2 * l + 1) (by omega), zero_mul, zero_mul]
  have hzero_oe : ∑ j ∈ Finset.range K, ∑ l ∈ Finset.range (K + 1),
      D (2 * j + 1) (2 * l) * chebT (2 * j + 1) x * chebT (2 * l) y = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
      rw [hD_parity (2 * j + 1) (2 * l) (by omega), zero_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero_eo, hzero_oe, add_zero, zero_add]

/-! ### Lemma 3: $L^2$-Square $B$-Completion (Zero Matrix Inversion!) -/

lemma l2_completion_general {M : ℕ} (p invP h : ℝ → ℝ) (φ : Fin M → ℝ → ℝ) (c : Fin M → ℝ)
    (hp_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < p x)
    (hpinv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p x * invP x = 1)
    (hi_ph2 : IntervalIntegrable (fun x => p x * h x ^ 2) volume (-1) 1)
    (hi_φh : ∀ j, IntervalIntegrable (fun x => φ j x * h x) volume (-1) 1)
    (hi_invφφ : ∀ j l, IntervalIntegrable (fun x => invP x * (φ j x * φ l x)) volume (-1) 1) :
    2 * (∑ j : Fin M, c j * ∫ x in (-1 : ℝ)..1, φ j x * h x) -
      (∑ j : Fin M, ∑ l : Fin M, c j * c l * ∫ x in (-1 : ℝ)..1, invP x * (φ j x * φ l x)) ≤
      ∫ x in (-1 : ℝ)..1, p x * h x ^ 2 := by
  let S : ℝ → ℝ := fun x => ∑ j : Fin M, c j * φ j x
  have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      2 * (S x * h x) - invP x * (S x) ^ 2 ≤ p x * h x ^ 2 := by
    intro x hx
    have hp := hp_pos x hx
    have hinv := hpinv x hx
    have hsq : 0 ≤ p x * (h x - invP x * S x) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have hexp : p x * (h x - invP x * S x) ^ 2 =
        p x * h x ^ 2 - 2 * (p x * invP x) * (S x * h x) + (p x * invP x) * (invP x * S x ^ 2) := by
      ring
    rw [hexp, hinv] at hsq
    linarith
  have hi_Sh : IntervalIntegrable (fun x => 2 * (S x * h x)) volume (-1) 1 := by
    have heq : (fun x => 2 * (S x * h x)) = fun x => ∑ j : Fin M, (2 * c j) * (φ j x * h x) := by
      ext x; dsimp only [S]; rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hsum := IntervalIntegrable.sum Finset.univ fun j _ => (hi_φh j).const_mul (2 * c j)
    have hfn : (∑ j : Fin M, fun x => (2 * c j) * (φ j x * h x)) =
        fun x => ∑ j : Fin M, (2 * c j) * (φ j x * h x) := by ext x; simp [Finset.sum_apply]
    rwa [hfn] at hsum
  have hi_invS2 : IntervalIntegrable (fun x => invP x * (S x) ^ 2) volume (-1) 1 := by
    have heq : (fun x => invP x * (S x) ^ 2) =
        fun x => ∑ j : Fin M, ∑ l : Fin M, (c j * c l) * (invP x * (φ j x * φ l x)) := by
      ext x; dsimp only [S]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [heq]
    have hsum := IntervalIntegrable.sum Finset.univ fun j _ =>
      IntervalIntegrable.sum Finset.univ fun l _ => (hi_invφφ j l).const_mul (c j * c l)
    have hfn : (∑ j : Fin M, ∑ l : Fin M, fun x => (c j * c l) * (invP x * (φ j x * φ l x))) =
        fun x => ∑ j : Fin M, ∑ l : Fin M, (c j * c l) * (invP x * (φ j x * φ l x)) := by
      ext x; simp [Finset.sum_apply]
    rwa [hfn] at hsum
  have hint := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hi_Sh.sub hi_invS2) hi_ph2 hpt
  rw [intervalIntegral.integral_sub hi_Sh hi_invS2] at hint
  have heval1 : ∫ x in (-1 : ℝ)..1, 2 * (S x * h x) =
      2 * ∑ j : Fin M, c j * ∫ x in (-1 : ℝ)..1, φ j x * h x := by
    have heq : (fun x => 2 * (S x * h x)) = fun x => ∑ j : Fin M, (2 * c j) * (φ j x * h x) := by
      ext x; dsimp only [S]; rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq, intervalIntegral.integral_finsetSum fun j _ => (hi_φh j).const_mul (2 * c j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  have heval2 : ∫ x in (-1 : ℝ)..1, invP x * (S x) ^ 2 =
      ∑ j : Fin M, ∑ l : Fin M, c j * c l * ∫ x in (-1 : ℝ)..1, invP x * (φ j x * φ l x) := by
    have heq : (fun x => invP x * (S x) ^ 2) =
        fun x => ∑ j : Fin M, ∑ l : Fin M, (c j * c l) * (invP x * (φ j x * φ l x)) := by
      ext x; dsimp only [S]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [heq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun l _ => (hi_invφφ j l).const_mul (c j * c l)]
      refine Finset.sum_congr rfl fun l _ => intervalIntegral.integral_const_mul _ _
    · intro j _
      have hsum := IntervalIntegrable.sum Finset.univ fun l _ => (hi_invφφ j l).const_mul (c j * c
        l)
      have hfn : (∑ l : Fin M, fun x => (c j * c l) * (invP x * (φ j x * φ l x))) =
          fun x => ∑ l : Fin M, (c j * c l) * (invP x * (φ j x * φ l x)) := by
        ext x; simp [Finset.sum_apply]
      rwa [hfn] at hsum
  linarith

/-! ### Lemma 4: Diagonally-Dominant Cholesky PSD Criterion & Rounding Budget -/

/-- **Lemma 4a (Diagonally-Dominant Quadratic Form Lower Bound)**:
If $E$ is symmetric and $E_{ii} - \sum_{j \ne i} |E_{ij}| \ge \delta$ for all $i$,
then $z^\top E z \ge \delta \|z\|_2^2$ for all $z \in \mathbb{R}^K$. -/
theorem quad_form_ge_of_diag_dom {K : ℕ} (E : Fin K → Fin K → ℝ) (δ : ℝ)
    (hsymm : ∀ i j, E i j = E j i)
    (hdd : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| + δ ≤ E i i) (z : Fin K → ℝ) :
    δ * ∑ i : Fin K, (z i) ^ 2 ≤ ∑ i : Fin K, ∑ j : Fin K, E i j * z i * z j := by
  have hdecomp :
      (∑ i : Fin K, ∑ j : Fin K, E i j * z i * z j) - δ * ∑ i : Fin K, (z i) ^ 2 =
      (∑ i : Fin K, (E i i - δ - ∑ j ∈ Finset.univ.erase i, |E i j|) * (z i) ^ 2) +
      (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (|E i j| * (z i) ^ 2 + 2 * E i j * z i * z j + |E i j| * (z j) ^ 2) := by
    have hsplit : ∀ i : Fin K, ∑ j : Fin K, E i j * z i * z j =
        E i i * (z i) ^ 2 + ∑ j ∈ Finset.univ.erase i, E i j * z i * z j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hswap : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, |E i j| * (z j) ^ 2 =
        ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, |E i j| * (z i) ^ 2 := by
      have h1 : ∀ i : Fin K, ∑ j ∈ Finset.univ.erase i, |E i j| * (z j) ^ 2 =
          ∑ j : Fin K, if j = i then 0 else |E i j| * (z j) ^ 2 := by
        intro i
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [Finset.mem_erase]
      have h2 : ∀ i : Fin K, ∑ j ∈ Finset.univ.erase i, |E i j| * (z i) ^ 2 =
          ∑ j : Fin K, if j = i then 0 else |E i j| * (z i) ^ 2 := by
        intro i
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [Finset.mem_erase]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, hsymm]
    have hpair : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (|E i j| * (z i) ^ 2 + 2 * E i j * z i * z j + |E i j| * (z j) ^ 2) =
        2 * (∑ i : Fin K, (∑ j ∈ Finset.univ.erase i, |E i j|) * (z i) ^ 2) +
        2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, E i j * z i * z j) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      have hpull : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, |E i j| * (z i) ^ 2 =
          ∑ i : Fin K, (∑ j ∈ Finset.univ.erase i, |E i j|) * (z i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      have h2pull : ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, 2 * E i j * z i * z j =
          2 * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, E i j * z i * z j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hpull, h2pull]
      ring
    simp_rw [hsplit]
    rw [hpair, Finset.sum_add_distrib, Finset.mul_sum]
    have hsub : ∑ i : Fin K, (E i i - δ - ∑ j ∈ Finset.univ.erase i, |E i j|) * (z i) ^ 2 =
        (∑ i : Fin K, E i i * (z i) ^ 2) - (∑ i : Fin K, δ * (z i) ^ 2) -
        (∑ i : Fin K, (∑ j ∈ Finset.univ.erase i, |E i j|) * (z i) ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsub]
    ring
  have h1 : 0 ≤ ∑ i : Fin K, (E i i - δ - ∑ j ∈ Finset.univ.erase i, |E i j|) * (z i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hdd i]) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      (|E i j| * (z i) ^ 2 + 2 * E i j * z i * z j + |E i j| * (z j) ^ 2) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases le_or_gt 0 (E i j) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have : E i j * z i ^ 2 + 2 * E i j * z i * z j + E i j * z j ^ 2 = E i j * (z i + z j) ^ 2 :=
        by ring
      rw [this]; positivity
    · rw [abs_of_neg hneg]
      have : -E i j * z i ^ 2 + 2 * E i j * z i * z j + -E i j * z j ^ 2 = (-E i j) * (z i - z j) ^
        2 := by ring
      rw [this]; exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **Lemma 4b (Entrywise Perturbation Bound on Quadratic Forms)**:
if $|\Delta_{jl}| \le \varepsilon$ for all $j, l \in \text{Fin } m$, then
$|u^\top \Delta u| \le \varepsilon m \|u\|_2^2$. -/
lemma quad_form_abs_le_of_entry_bound {m : ℕ} (Δ : Fin m → Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hΔ : ∀ j l, |Δ j l| ≤ ε) (u : Fin m → ℝ) :
    |∑ j : Fin m, ∑ l : Fin m, Δ j l * u j * u l| ≤ ε * (m : ℝ) * ∑ j : Fin m, (u j) ^ 2 := by
  have h1 : |∑ j : Fin m, ∑ l : Fin m, Δ j l * u j * u l| ≤
      ∑ j : Fin m, ∑ l : Fin m, ε * (|u j| * |u l|) := by
    calc |∑ j : Fin m, ∑ l : Fin m, Δ j l * u j * u l|
        ≤ ∑ j : Fin m, |∑ l : Fin m, Δ j l * u j * u l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, ∑ l : Fin m, |Δ j l * u j * u l| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, ∑ l : Fin m, ε * (|u j| * |u l|) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hΔ j l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : ∑ j : Fin m, ∑ l : Fin m, ε * (|u j| * |u l|) =
      ε * (∑ j : Fin m, |u j|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hcs : (∑ j : Fin m, |u j|) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, (u j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ)) (fun j => |u j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  calc |∑ j : Fin m, ∑ l : Fin m, Δ j l * u j * u l|
      ≤ ε * (∑ j : Fin m, |u j|) ^ 2 := h2 ▸ h1
    _ ≤ ε * ((m : ℝ) * ∑ j : Fin m, (u j) ^ 2) := mul_le_mul_of_nonneg_left hcs hε
    _ = ε * (m : ℝ) * ∑ j : Fin m, (u j) ^ 2 := by ring

/-- **Lemma 4c (Frobenius Norm Bound)**: $\|B z\|_2^2 \le \|B\|_F^2 \|z\|_2^2$. -/
lemma sum_sq_matVec_le_frob {m n : ℕ} (B : Fin m → Fin n → ℝ) (z : Fin n → ℝ) :
    ∑ j : Fin m, (∑ i : Fin n, B j i * z i) ^ 2 ≤
      (∑ j : Fin m, ∑ i : Fin n, (B j i) ^ 2) * ∑ i : Fin n, (z i) ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => B j i) z

/-- **Lemma 4d (Gram-Square Nonnegativity)**: $z^\top R^\top R z = \|R z\|_2^2 \ge 0$. -/
lemma quad_form_transpose_mul_self_nonneg {K : ℕ} (R : Fin K → Fin K → ℝ) (z : Fin K → ℝ) :
    0 ≤ ∑ i : Fin K, ∑ j : Fin K, (∑ p : Fin K, R p i * R p j) * z i * z j := by
  have heq : ∑ i : Fin K, ∑ j : Fin K, (∑ p : Fin K, R p i * R p j) * z i * z j =
      ∑ p : Fin K, (∑ i : Fin K, R p i * z i) ^ 2 := by
    have h1 : ∀ i j, (∑ p : Fin K, R p i * R p j) * z i * z j =
        ∑ p : Fin K, (R p i * z i) * (R p j * z j) := by
      intro i j
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp_rw [h1]
    trans ∑ p : Fin K, ∑ i : Fin K, ∑ j : Fin K, (R p i * z i) * (R p j * z j)
    · rw [Finset.sum_comm]
      have hswap : ∀ i : Fin K, ∑ j : Fin K, ∑ p : Fin K, R p i * z i * (R p j * z j) =
          ∑ p : Fin K, ∑ j : Fin K, R p i * z i * (R p j * z j) := fun _ => Finset.sum_comm
      rw [Finset.sum_comm]
      simp_rw [hswap]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [sq, Finset.sum_mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun p _ => sq_nonneg _


/-! ### Clenshaw Bivariate Recurrence Identity -/

/-- Pure algebraic Clenshaw summation identity for Chebyshev series. -/
lemma clenshaw_scalar {N : ℕ} (c : ℕ → ℝ) (b : ℕ → ℝ) (u : ℝ)
    (hb_zero : ∀ k, N + 1 ≤ k → b k = 0)
    (hb_rec : ∀ k, 1 ≤ k → k ≤ N → b k = c k + 2 * u * b (k + 1) - b (k + 2)) :
    c 0 + u * b 1 - b 2 = ∑ k ∈ Finset.range (N + 1), c k * chebT k u := by
  have h1 : ∀ k ∈ Finset.range N,
      c (k + 1) * chebT (k + 1) u =
        b (k + 1) * chebT (k + 1) u - 2 * u * b (k + 2) * chebT (k + 1) u + b (k + 3) * chebT (k +
          1) u := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hr := hb_rec (k + 1) (by omega) (by omega)
    linear_combination -chebT (k + 1) u * hr
  rw [Finset.sum_range_succ' (fun k => c k * chebT k u) N]
  rw [Finset.sum_congr rfl h1]
  have htele : ∀ M,
      (∑ k ∈ Finset.range M,
        (b (k + 1) * chebT (k + 1) u - 2 * u * b (k + 2) * chebT (k + 1) u + b (k + 3) * chebT (k +
          1) u)) =
      u * b 1 - b 2 - b (M + 1) * chebT (M + 1) u + b (M + 2) * chebT M u := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, chebT]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hT : chebT (m + 2) u = 2 * u * chebT (m + 1) u - chebT m u := rfl
      linear_combination b (m + 2) * hT
  have hN := htele N
  rw [hb_zero (N + 1) (by omega), hb_zero (N + 2) (by omega)] at hN
  simp only [chebT] at hN ⊢
  linarith

/-- Clenshaw bivariate Chebyshev factorization theorem:
if `B k` satisfies the bivariate Clenshaw recurrence `B k = c_k E_{0,0} + mulXY (B (k+1)) - B (k+2)`
with `c (2*d) = autocorr K q d` and `c (2*d+1) = 0`, and `D = c_0 E_{0,0} + (1/2) mulXY (B 1) - B
2`,
then `weightPoly K q (x - y)` equals the exact even/odd bilinear expansion given by `D`! -/
theorem weightPoly_eq_clenshaw_bilinear {K : ℕ} (q : ℕ → ℝ)
    (B : ℕ → ℕ → ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (hB_zero : ∀ k, 2 * K + 1 ≤ k → ∀ j l, B k j l = 0)
    (hB_supp : ∀ k j l, 2 * K + 1 - k ≤ j + l → B k j l = 0)
    (hB_rec : ∀ k, 1 ≤ k → k ≤ 2 * K → ∀ j l,
      B k j l = (if j = 0 ∧ l = 0 then (if k % 2 = 0 then autocorr K q (k / 2) else 0) else 0) +
        mulXY (B (k + 1)) j l - B (k + 2) j l)
    (hD_eq : ∀ j l,
      D j l = (if j = 0 ∧ l = 0 then autocorr K q 0 else 0) +
        (1 / 2 : ℝ) * mulXY (B 1) j l - B 2 j l)
    (hD_parity : ∀ j l, (j + l) % 2 = 1 → D j l = 0) (x y : ℝ) :
    weightPoly K q (x - y) =
      (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        D (2 * j) (2 * l) * chebT (2 * j) x * chebT (2 * l) y) +
      (∑ j ∈ Finset.range K, ∑ l ∈ Finset.range K,
        D (2 * j + 1) (2 * l + 1) * chebT (2 * j + 1) x * chebT (2 * l + 1) y) := by
  let c : ℕ → ℝ := fun k => if k % 2 = 0 then autocorr K q (k / 2) else 0
  let b : ℕ → ℝ := fun k => evalBilin (2 * K + 1) (B k) x y
  have hE00 : ∀ (v : ℝ) (M : ℕ), 0 < M →
      evalBilin M (fun j l => if j = 0 ∧ l = 0 then v else 0) x y = v := by
    intro v M hM
    unfold evalBilin
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [chebT]
      · intro l _ hl; simp [hl]
      · intro h0; exact absurd (Finset.mem_range.mpr hM) h0
    · intro j _ hj
      exact Finset.sum_eq_zero fun l _ => by simp [hj]
    · intro h0; exact absurd (Finset.mem_range.mpr hM) h0
  have hb_zero : ∀ k, 2 * K + 1 ≤ k → b k = 0 := fun k hk =>
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
      rw [hB_zero k hk j l, zero_mul, zero_mul]
  have hmulXY_eval : ∀ k, 1 ≤ k →
      evalBilin (2 * K + 1) (mulXY (B k)) x y = (x - y) * b k := by
    intro k hk
    have hsupp2K : ∀ j l, 2 * K ≤ j ∨ 2 * K ≤ l → B k j l = 0 := fun j l h =>
      hB_supp k j l (by omega)
    have h1 := evalBilin_mulXY (M := 2 * K) (B k) hsupp2K x y
    have h2 : evalBilin (2 * K) (B k) x y = b k := by
      dsimp only [b]; unfold evalBilin
      rw [Finset.sum_range_succ]
      have hlast : ∑ l ∈ Finset.range (2 * K + 1), B k (2 * K) l * chebT (2 * K) x * chebT l y =
        0 :=
        Finset.sum_eq_zero fun l _ => by rw [hsupp2K (2 * K) l (Or.inl le_rfl), zero_mul, zero_mul]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ, hsupp2K j (2 * K) (Or.inr le_rfl), zero_mul, zero_mul, add_zero]
    rw [h1, h2]
  have hb_rec : ∀ k, 1 ≤ k → k ≤ 2 * K → b k = c k + 2 * ((x - y) / 2) * b (k + 1) - b (k + 2) := by
    intro k hk1 hk2
    dsimp only [b]
    have hlin : evalBilin (2 * K + 1) (B k) x y =
        evalBilin (2 * K + 1) (fun j l => if j = 0 ∧ l = 0 then c k else 0) x y +
        evalBilin (2 * K + 1) (mulXY (B (k + 1))) x y -
        evalBilin (2 * K + 1) (B (k + 2)) x y := by
      unfold evalBilin
      simp_rw [hB_rec k hk1 hk2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by dsimp only [c]; ring
    rw [hlin, hE00 (c k) (2 * K + 1) (by omega), hmulXY_eval (k + 1) (by omega)]
    ring
  have hD_eval : evalBilin (2 * K + 1) D x y = c 0 + ((x - y) / 2) * b 1 - b 2 := by
    have hlin : evalBilin (2 * K + 1) D x y =
        evalBilin (2 * K + 1) (fun j l => if j = 0 ∧ l = 0 then c 0 else 0) x y +
        (1 / 2 : ℝ) * evalBilin (2 * K + 1) (mulXY (B 1)) x y -
        evalBilin (2 * K + 1) (B 2) x y := by
      unfold evalBilin
      simp_rw [hD_eq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc0 : c 0 = autocorr K q 0 := by simp [c]
      rw [hc0]; ring
    rw [hlin, hE00 (c 0) (2 * K + 1) (by omega), hmulXY_eval 1 le_rfl]
    dsimp only [b]; ring
  have hclen := clenshaw_scalar c b ((x - y) / 2) hb_zero hb_rec
  have hsplit_range : ∀ f : ℕ → ℝ,
      ∑ n ∈ Finset.range (2 * K + 1), f n =
      (∑ j ∈ Finset.range (K + 1), f (2 * j)) + (∑ j ∈ Finset.range K, f (2 * j + 1)) := by
    intro f
    clear hclen hD_eval hb_rec hmulXY_eval hb_zero hE00 b c hD_parity hD_eq hB_rec hB_supp hB_zero
    induction K with
    | zero => simp
    | succ m ih =>
      have e : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by omega
      have e2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, e2,
        Finset.sum_range_succ (fun j => f (2 * j)) (m + 1),
        Finset.sum_range_succ (fun j => f (2 * j + 1)) m]
      ring
  have hsum_w : ∑ k ∈ Finset.range (2 * K + 1), c k * chebT k ((x - y) / 2) = weightPoly K q (x -
    y) := by
    rw [hsplit_range]
    have hodd : ∑ j ∈ Finset.range K, c (2 * j + 1) * chebT (2 * j + 1) ((x - y) / 2) = 0 :=
      Finset.sum_eq_zero fun j _ => by dsimp only [c]; simp [Nat.add_mod]
    rw [hodd, add_zero]
    unfold weightPoly
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [c]
    simp [Nat.mul_mod_right]
  have hD_split : evalBilin (2 * K + 1) D x y =
      (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        D (2 * j) (2 * l) * chebT (2 * j) x * chebT (2 * l) y) +
      (∑ j ∈ Finset.range K, ∑ l ∈ Finset.range K,
        D (2 * j + 1) (2 * l + 1) * chebT (2 * j + 1) x * chebT (2 * l + 1) y) := by
    unfold evalBilin
    rw [hsplit_range]
    simp_rw [hsplit_range]
    have hzero_eo : ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range K,
        D (2 * j) (2 * l + 1) * chebT (2 * j) x * chebT (2 * l + 1) y = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
        rw [hD_parity (2 * j) (2 * l + 1) (by omega), zero_mul, zero_mul]
    have hzero_oe : ∑ j ∈ Finset.range K, ∑ l ∈ Finset.range (K + 1),
        D (2 * j + 1) (2 * l) * chebT (2 * j + 1) x * chebT (2 * l) y = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
        rw [hD_parity (2 * j + 1) (2 * l) (by omega), zero_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero_eo, hzero_oe, add_zero, zero_add]
  linarith

end Erdos36
