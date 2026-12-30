/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.TypeSum.Twist3
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The far part of estimate (5) in degree three

For the single prime `p = pThree n`, the alphabet `ZMod p × ZMod p` has `p² = O(n^{0.98})`
letters, so every word has support at most `p²` and the plain Lemma 2.1 bound
(`far_word_bound` with the single-prime far type `isFar_twist_prime`) can be summed over all
supports: the number of types contributes only `exp(O(n^{0.98} log n)) = exp(o(n))`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex Filter Topology

variable {n : ℕ}

/-- **Lemma 2.1 for a far word at a single prime.** -/
theorem small_word_bound_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) (hn0 : 0 < n)
    (hn : Even (n * 3)) (t : Fin n → ZMod p × ZMod p) {T : ℕ}
    (hx : ¬ NearConst T (fun i => (t i).1)) (hy : ¬ NearConst T (fun i => (t i).2)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδT : δ * n < T + 1) :
    ‖pairExpC n 3 (fun σ => ∏ s : Fin n × Fin 3, twPhi p (0 : ZMod p).val (t s.1) (t (σ s).1))‖ ≤
      (p : ℝ) ^ n * typeFac t * (1 - (δ / 1000) ^ 2) ^ ((n : ℝ) / 2) := by
  rw [ZMod.val_zero]
  have h := far_word_bound (d := 3) (by norm_num) hn0 hn
    (Equiv.ofBijective _ (twEmb_bijective p 0)) (isBichar_twW p 0)
    (twPhi p 0) (twW_emb p 0) t hδ0 hδ1 (isFar_twist_prime hp hp2 hn0 t hx hy hδT)
  have hmin : min (2 * (1 / ((3 : ℕ) : ℝ))) (1 - 2 * (1 / ((3 : ℕ) : ℝ))) = 1 / 3 := by
    norm_num [min_def]
  have hs : 0 ≤ 1 - (δ / 1000) ^ 2 := by nlinarith
  rw [hmin, show (1 / ((3 : ℕ) : ℝ)) = 1 / 3 by norm_num,
    rpow_third_pow hs (Nat.cast_nonneg _) hn, card_sq_rpow] at h
  refine h.trans (le_of_eq ?_)
  unfold typeFac
  push_cast
  ring

/-- The support of a word is at most the alphabet size. -/
theorem card_supp_le_card {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} (t : Fin N → Λ) :
    (univ.filter fun a => cnt t a ≠ 0).card ≤ Fintype.card Λ :=
  (card_filter_le _ _).trans (le_of_eq card_univ)

/-- `(p² + 1) log (80 n²) ≤ c n` eventually: the type count is `exp(o(n))`. -/
theorem eventually_far_count {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((pThree n : ℝ) ^ 2 + 1) * Real.log (80 * (n : ℝ) ^ 2) ≤ c * n := by
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 50 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hy.eventually (eventually_log_le_mul (ε := c / 3400) (by positivity)),
    hy.eventually_ge_atTop (34 * Real.log 80 / c), eventually_ge_atTop 1] with n hlog hbig hn1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set y := (n : ℝ) ^ (1 / 50 : ℝ) with hydef
  have hlogy : Real.log y = Real.log n / 50 := by rw [hydef, Real.log_rpow hn0]; ring
  set z := (n : ℝ) ^ (49 / 100 : ℝ) with hzdef
  have hz1 : 1 ≤ z := Real.one_le_rpow hn (by norm_num)
  have hzy : z ^ 2 * y = n := by
    rw [hzdef, hydef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  have hp := pThree_le n
  have hp0 : (0 : ℝ) ≤ pThree n := (pThree_pos n).le
  have hp4 : (pThree n : ℝ) ≤ 4 * z := by linarith
  have hp2 : (pThree n : ℝ) ^ 2 + 1 ≤ 17 * z ^ 2 := by nlinarith
  have hL0 : 0 ≤ Real.log (80 * (n : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (80 * (n : ℝ) ^ 2) = Real.log 80 + 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hlogn : Real.log n = 50 * Real.log y := by rw [hlogy]; ring
  have key : 17 * Real.log (80 * (n : ℝ) ^ 2) ≤ c * y := by
    rw [hL, hlogn]
    have h1 : 34 * Real.log 80 ≤ c * y := by
      rw [div_le_iff₀ hc] at hbig; linarith
    have h2 : 1700 * Real.log y ≤ c / 2 * y := by
      have : Real.log y ≤ c / 3400 * y := hlog
      linarith
    linarith
  calc ((pThree n : ℝ) ^ 2 + 1) * Real.log (80 * (n : ℝ) ^ 2)
      ≤ 17 * z ^ 2 * Real.log (80 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hp2 hL0
    _ = z ^ 2 * (17 * Real.log (80 * (n : ℝ) ^ 2)) := by ring
    _ ≤ z ^ 2 * (c * y) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = c * n := by rw [← hzy]; ring

theorem pThree_ne_two {n : ℕ} (hn : 1 ≤ n) : pThree n ≠ 2 := by
  have hm : 1 ≤ ⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have : (1 : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    exact_mod_cast this
  have := (bertrandPrime_spec (m := ⌊(n : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1) (by omega)).2.1
  unfold pThree
  omega

theorem pThree_sq_le {n : ℕ} (hn : 1 ≤ n) : (pThree n : ℝ) ^ 2 ≤ 16 * n := by
  have hp := pThree_le n
  have hp0 : (0 : ℝ) ≤ pThree n := (pThree_pos n).le
  have h49 := rpow_49_le_sqrt n hn
  have hz1 : (1 : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h4 : (pThree n : ℝ) ≤ 4 * Real.sqrt n := by linarith
  nlinarith

/-- The support sum with all supports at most `M`. -/
theorem sum_supp_le_pow {N M : ℕ} {X E0 Q : ℝ} (hQ : 0 ≤ Q) (hE0 : 0 ≤ E0)
    (hX : Q * N * (Real.exp 1 * Real.sqrt 3) ≤ X) (hX1 : 1 ≤ X) :
    ∑ k ∈ range (N + 1), (Q * N) ^ k / ((k.factorial : ℝ) ^ 2) *
        ((Real.exp 1 * Real.sqrt 3) ^ k * (if k ≤ M then E0 else 0)) ≤
      (M + 1) * X ^ M * E0 := by
  have hterm : ∀ k ∈ range (N + 1), (Q * N) ^ k / ((k.factorial : ℝ) ^ 2) *
      ((Real.exp 1 * Real.sqrt 3) ^ k * (if k ≤ M then E0 else 0)) ≤
        if k ≤ M then X ^ M * E0 else 0 := by
    intro k _
    split_ifs with hk
    · have hf : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k.factorial
          := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
        nlinarith
      have hQN : 0 ≤ (Q * N) ^ k := by positivity
      have h1 : (Q * N) ^ k / ((k.factorial : ℝ) ^ 2) ≤ (Q * N) ^ k :=
        div_le_self hQN hf
      have h2 : (Q * N) ^ k * (Real.exp 1 * Real.sqrt 3) ^ k ≤ X ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hX k
      have h3 : X ^ k ≤ X ^ M := pow_le_pow_right₀ hX1 hk
      calc (Q * N) ^ k / ((k.factorial : ℝ) ^ 2) * ((Real.exp 1 * Real.sqrt 3) ^ k * E0)
          ≤ (Q * N) ^ k * ((Real.exp 1 * Real.sqrt 3) ^ k * E0) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((Q * N) ^ k * (Real.exp 1 * Real.sqrt 3) ^ k) * E0 := by ring
        _ ≤ X ^ M * E0 := mul_le_mul_of_nonneg_right (h2.trans h3) hE0
    · simp
  refine (sum_le_sum hterm).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hc : ((range (N + 1)).filter fun k => k ≤ M).card ≤ M + 1 := by
    calc ((range (N + 1)).filter fun k => k ≤ M).card ≤ (range (M + 1)).card := by
          refine card_le_card fun k hk => ?_
          simp only [mem_filter, mem_range] at hk ⊢
          omega
      _ = M + 1 := card_range _
  have : (((range (N + 1)).filter fun k => k ≤ M).card : ℝ) ≤ M + 1 := by exact_mod_cast hc
  have h0 : 0 ≤ X ^ M * E0 := by positivity
  nlinarith

/-- The numerical tail of the far sum. -/
theorem far_support_sum_le {p : ℕ} [NeZero p] (hp1 : 1 ≤ p) (hn3 : 3 ≤ n)
    (hsq : (p : ℝ) ^ 2 ≤ 16 * n) {c0 E0 : ℝ} (hE0 : 0 ≤ E0)
    (hE0eq : E0 = Real.exp (-(c0 * n)))
    (hcount : ((p : ℝ) ^ 2 + 1) * Real.log (80 * (n : ℝ) ^ 2) ≤ c0 / 2 * n) :
    Real.exp 1 * ∑ k ∈ range (n + 1),
        ((Fintype.card (ZMod p × ZMod p) : ℝ) * n) ^ k / ((k.factorial : ℝ) ^ 2) *
          ((Real.exp 1 * Real.sqrt 3) ^ k * (if k ≤ p * p then E0 else 0)) ≤
      Real.exp 1 * Real.exp (-(c0 / 2 * n)) := by
  have hcardL : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) * p := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rw [hcardL]
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hn1' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have he : Real.exp 1 * Real.sqrt 3 ≤ 5 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.sqrt 3 ≤ 1.75 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have he1 : 2 ≤ Real.exp 1 * Real.sqrt 3 := by
    have h1 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : 1 ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (p : ℝ) * p * n * (Real.exp 1 * Real.sqrt 3) := ⟨_, rfl⟩
  have hPP : (1 : ℝ) ≤ (p : ℝ) * p := by nlinarith
  have hPPn : (1 : ℝ) ≤ (p : ℝ) * p * n := by nlinarith
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  have hS := sum_supp_le_pow (N := n) (M := p * p) (E0 := E0) (Q := (p : ℝ) * p)
    (by positivity) hE0 (le_of_eq hX.symm) hX1
  have hM1 : (((p * p : ℕ) : ℝ) + 1) ≤ X := by
    push_cast
    have h0 : (0 : ℝ) ≤ (p : ℝ) * p := by positivity
    have h6 : (2 : ℝ) ≤ n * (Real.exp 1 * Real.sqrt 3) := by nlinarith
    have : (p : ℝ) * p * 2 ≤ X := by
      rw [hX, mul_assoc ((p : ℝ) * p)]
      exact mul_le_mul_of_nonneg_left h6 h0
    linarith
  have hXle : X ≤ 80 * (n : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (p : ℝ) * p * n := by positivity
    rw [hX]
    calc (p : ℝ) * p * n * (Real.exp 1 * Real.sqrt 3) ≤ (p : ℝ) * p * n * 5 :=
          mul_le_mul_of_nonneg_left he h0
      _ ≤ (16 * n) * n * 5 := by nlinarith
      _ = 80 * (n : ℝ) ^ 2 := by ring
  have hX0 : 0 < X := by linarith
  have hpow : (((p * p : ℕ) : ℝ) + 1) * X ^ (p * p) ≤ Real.exp (c0 / 2 * n) := by
    calc (((p * p : ℕ) : ℝ) + 1) * X ^ (p * p) ≤ X * X ^ (p * p) :=
          mul_le_mul_of_nonneg_right hM1 (by positivity)
      _ = X ^ (p * p + 1) := by ring
      _ = Real.exp (((p * p + 1 : ℕ) : ℝ) * Real.log X) := by
          rw [Real.exp_natCast_mul, Real.exp_log hX0]
      _ ≤ Real.exp (c0 / 2 * n) := by
          rw [Real.exp_le_exp]
          have hlogX : Real.log X ≤ Real.log (80 * (n : ℝ) ^ 2) := Real.log_le_log hX0 hXle
          have : ((p * p + 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 + 1 := by push_cast; ring
          rw [this]
          calc ((p : ℝ) ^ 2 + 1) * Real.log X
              ≤ ((p : ℝ) ^ 2 + 1) * Real.log (80 * (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hlogX (by positivity)
            _ ≤ c0 / 2 * n := hcount
  calc Real.exp 1 * ∑ k ∈ range (n + 1), ((p : ℝ) * p * n) ^ k / ((k.factorial : ℝ) ^ 2) *
        ((Real.exp 1 * Real.sqrt 3) ^ k * (if k ≤ p * p then E0 else 0))
      ≤ Real.exp 1 * ((((p * p : ℕ) : ℝ) + 1) * X ^ (p * p) * E0) :=
        mul_le_mul_of_nonneg_left hS (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * (Real.exp (c0 / 2 * n) * Real.exp (-(c0 * n))) := by
        rw [← hE0eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hE0)
          (Real.exp_pos 1).le
    _ = Real.exp 1 * Real.exp (-(c0 / 2 * n)) := by
        rw [← Real.exp_add]; congr 2; ring

open Classical in
/-- **The far part of (5) in degree three.** -/
theorem fourier5_far_three {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > 0, ∃ C : ℝ, ∀ᶠ n in evenAtTop 3, ∀ [NeZero (pThree n)],
      ∀ g : (Fin n → ZMod (pThree n)) → ℂ, (∀ x, ‖g x‖ ≤ 1) →
        (∀ x, NearConst ⌊δ * n⌋₊ x → g x = 0) →
        ‖twistForm n 3 (pThree n) g (fun _ => 1) 0 -
            fourierForm n 3 (pThree n) g (NearConst ⌊δ * n⌋₊) (fun _ => 1)‖ ≤
          C * Real.exp (-(c * n)) := by
  have hs0 : 0 < (δ / 1000) ^ 2 := by positivity
  have hs1 : (δ / 1000) ^ 2 < 1 := by
    have : δ / 1000 ≤ 1 / 1000 := by linarith
    have h0 : 0 ≤ δ / 1000 := by positivity
    nlinarith
  have hlog1 : Real.log (1 - (δ / 1000) ^ 2) < 0 := Real.log_neg (by linarith) (by linarith)
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = -Real.log (1 - (δ / 1000) ^ 2) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c0 := by rw [hc0def]; linarith
  refine ⟨c0 / 2, by positivity, Real.exp 1, ?_⟩
  have hev3 : ∀ᶠ n in evenAtTop 3, Even (n * 3) :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hle : evenAtTop 3 ≤ atTop := inf_le_left
  filter_upwards [hev3, hle (eventually_far_count (c := c0 / 2) (by positivity)),
    hle (eventually_ge_atTop 3)] with n hn hcount hn3
  intro inst g hg1 hg0
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hp := pThree_prime n
  have hp2 := pThree_ne_two hn1
  have hE0 : 0 ≤ (1 - (δ / 1000) ^ 2) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hE0eq : (1 - (δ / 1000) ^ 2) ^ ((n : ℝ) / 2) = Real.exp (-(c0 * n)) := by
    rw [Real.rpow_def_of_pos (by linarith), hc0def]
    congr 1
    ring
  rw [twist_zero_sub_fourier_eq]
  have key := sum_admitted_le (Λ := ZMod (pThree n) × ZMod (pThree n)) (N := n) (q := pThree n)
    (NeZero.pos (pThree n))
    (fun t => ¬ NearConst ⌊δ * n⌋₊ (fun i => (t i).1) ∧ ¬ NearConst ⌊δ * n⌋₊ (fun i => (t i).2))
    (fun t => if NearConst ⌊δ * n⌋₊ (fun i => (t i).2) then 0 else g (fun i => (t i).1))
    (fun t => pairExpC n 3 (fun σ => ∏ s : Fin n × Fin 3,
            twPhi (pThree n) (0 : ZMod (pThree n)).val (t s.1) (t (σ s).1)))
    (fun t => by
      split_ifs
      · simp
      · exact hg1 _)
    (fun t ht => by
      rw [not_and_or] at ht
      rcases ht with ht | ht
      · rw [not_not] at ht
        split_ifs
        · rfl
        · exact hg0 _ ht
      · rw [not_not] at ht
        simp [ht])
    (fun k => if k ≤ pThree n * pThree n then (1 - (δ / 1000) ^ 2) ^ ((n : ℝ) / 2) else 0)
    (fun k => by
      split_ifs
      · exact hE0
      · exact le_rfl)
    (fun t ht => by
      obtain ⟨hx, hy⟩ := ht
      have hsupp : (univ.filter fun a => cnt t a ≠ 0).card ≤ pThree n * pThree n := by
        have := card_supp_le_card t
        rwa [Fintype.card_prod, ZMod.card] at this
      simp only [hsupp, ↓reduceIte]
      exact small_word_bound_prime hp hp2 hn0 hn t hx hy hδ0 hδ1 (Nat.lt_floor_add_one _))
  exact key.trans (far_support_sum_le hp.one_lt.le hn3 (pThree_sq_le hn1) hE0 hE0eq hcount)

end SharpSingularity
