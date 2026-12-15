/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.TypeSum.Twist3
public import LeanPool.SharpSingularity.NearDual.Release
public import LeanPool.SharpSingularity.NearDual.NearExp
public import LeanPool.SharpSingularity.TypeSum.Params
public import LeanPool.SharpSingularity.TypeSum.Occupancy
public import LeanPool.SharpSingularity.TypeSum.Asymp

/-!
# Superpolynomial smallness in degree three

With `p = pThree n`, `r = rThree B n`, `q = p r`, `cap = ⌊n^{0.99}⌋`, `T = ⌊δ n⌋`,
`L = n / (cap + 1)`:

* (11): `P(E_p) ≤ n^{1/2 - 0.47 n^{0.99}}`;
* the release error `|N_q| (P(N_p) + P(N_r))` and its one-prime analogue;
* the nonzero-mode bound `p |{z : |supp z| ≤ T}| (p+1)^L (2L/p)^{n - 3T}`;
* the short-support count against `P(E_p)`;

are all `o(n^{-K})` for every `K`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

instance (n : ℕ) : NeZero (pThree n) := ⟨(pThree_prime n).ne_zero⟩

instance (B : ℝ) (n : ℕ) : NeZero (rThree B n) := ⟨(rThree_prime B n).ne_zero⟩

variable {n : ℕ}


/-! ### Generic tools -/

/-- If `0 ≤ X n ≤ n^{-h n}` eventually with `h → ∞`, then `n^K X n → 0`. -/
theorem tendsto_mul_of_le_rpow {X h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hX : ∀ᶠ n : ℕ in atTop, 0 ≤ X n ∧ X n ≤ (n : ℝ) ^ (-h n)) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K * X n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hX] with n hn
    exact mul_nonneg (by positivity) hn.1
  · filter_upwards [hX, hh.eventually_ge_atTop ((K : ℝ) + 1), eventually_ge_atTop 1] with
      n hn hK hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    calc (n : ℝ) ^ K * X n ≤ (n : ℝ) ^ K * (n : ℝ) ^ (-h n) :=
          mul_le_mul_of_nonneg_left hn.2 (by positivity)
      _ ≤ (n : ℝ) ^ K * (n : ℝ) ^ (-((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1' (by linarith))
            (by positivity)
      _ = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn0,
            show (K : ℝ) + -((K : ℝ) + 1) = -1 by ring, Real.rpow_neg_one]

theorem tendsto_lin_rpow {c a : ℝ} (b : ℝ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun n : ℕ => c * (n : ℝ) ^ a - b) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact (tendsto_atTop_add_const_right _ (-b) (h1.const_mul_atTop hc)).congr fun n => by ring

theorem tendsto_lin_nat {c : ℝ} (b : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * (n : ℝ) - b) atTop atTop :=
  (tendsto_atTop_add_const_right _ (-b)
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).congr fun n => by ring

/-- `d n^{a'} ≤ c n^a` eventually when `a' < a`. -/
theorem eventually_rpow_le {a a' c : ℝ} (d : ℝ) (h : a' < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ^ a' ≤ c * (n : ℝ) ^ a := by
  filter_upwards [eventually_rpow_gt (sub_pos.mpr h) (|d| / c), eventually_ge_atTop 1] with
    n hn hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsplit : (n : ℝ) ^ a = (n : ℝ) ^ a' * (n : ℝ) ^ (a - a') := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [hsplit]
  have h1 : 0 ≤ (n : ℝ) ^ a' := by positivity
  have h2 : |d| < c * (n : ℝ) ^ (a - a') := by rwa [div_lt_iff₀ hc, mul_comm] at hn
  calc d * (n : ℝ) ^ a' ≤ |d| * (n : ℝ) ^ a' := mul_le_mul_of_nonneg_right (le_abs_self d) h1
    _ ≤ (c * (n : ℝ) ^ (a - a')) * (n : ℝ) ^ a' := mul_le_mul_of_nonneg_right h2.le h1
    _ = c * ((n : ℝ) ^ a' * (n : ℝ) ^ (a - a')) := by ring

theorem one_le_rpow_nat (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) : (1 : ℝ) ≤ (n : ℝ) ^ a :=
  Real.one_le_rpow (by exact_mod_cast hn) ha

theorem rpow_comb (hn : 1 ≤ n) {a b c : ℝ} (h : a + b = c) :
    (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ c := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), h]

theorem pow_le_rpow_nat {x a : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (n : ℝ) ^ a) (k : ℕ) :
    x ^ k ≤ (n : ℝ) ^ (a * k) := by
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact pow_le_pow_left₀ hx0 hx k

theorem inv_pow_le_rpow_nat (hn : 1 ≤ n) {x a : ℝ} (hx : (n : ℝ) ^ a ≤ x) (k : ℕ) :
    (x ^ k)⁻¹ ≤ (n : ℝ) ^ (-(a * k)) := by
  have h0 : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) a
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact inv_anti₀ (pow_pos h0 k) (pow_le_pow_left₀ h0.le hx k)

/-! ### The parameters -/

theorem eventually_pThree_add_one_le {a : ℝ} (ha : 49 / 100 < a) :
    ∀ᶠ n : ℕ in atTop, (pThree n : ℝ) + 1 ≤ (n : ℝ) ^ a := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_le (a' := 49 / 100) (c := 1) 5 ha
    one_pos] with n hn h2
  have := pThree_le n
  have h1 := one_le_rpow_nat hn (a := 49 / 100) (by norm_num)
  linarith

theorem eventually_pThree_le {a : ℝ} (ha : 49 / 100 < a) :
    ∀ᶠ n : ℕ in atTop, (pThree n : ℝ) ≤ (n : ℝ) ^ a := by
  filter_upwards [eventually_pThree_add_one_le ha] with n hn
  linarith

theorem eventually_q_le {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ((pThree n * rThree B n : ℕ) : ℝ) ≤ (n : ℝ) ^ (6 / 10 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_le (a' := 1 / 2) (a := 6 / 10)
    (c := 1) (20 * B) (by norm_num) one_pos] with n hn h
  have := pThree_mul_rThree_le hB hn
  rw [Real.sqrt_eq_rpow] at this
  linarith

theorem rThree_le_q (B : ℝ) (n : ℕ) : (rThree B n : ℝ) ≤ ((pThree n * rThree B n : ℕ) : ℝ) := by
  have h := (pThree_prime n).one_lt
  push_cast
  have hr : (0 : ℝ) ≤ rThree B n := Nat.cast_nonneg _
  have hp : (1 : ℝ) ≤ pThree n := by exact_mod_cast h.le
  nlinarith

theorem eventually_rThree_ge {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 200 : ℝ) ≤ rThree B n := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_gt (y := 1 / 200) (by norm_num) 4] with
    n hn h4
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr := rThree_gt B n
  have hp := pThree_le n
  have hpp := pThree_pos n
  have h49 := one_le_rpow_nat hn (a := 49 / 100) (by norm_num)
  have hp4 : (pThree n : ℝ) ≤ 4 * (n : ℝ) ^ (49 / 100 : ℝ) := by linarith
  have hsq : Real.sqrt n =
      (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  have hx : (n : ℝ) ^ (1 / 200 : ℝ) ≤ B * Real.sqrt n / pThree n := by
    rw [le_div_iff₀ hpp, hsq]
    have hA : 0 ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by positivity
    have hC : 0 < (n : ℝ) ^ (49 / 100 : ℝ) := by positivity
    calc (n : ℝ) ^ (1 / 200 : ℝ) * pThree n
        ≤ (n : ℝ) ^ (1 / 200 : ℝ) * (4 * (n : ℝ) ^ (49 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp4 hA
      _ ≤ (n : ℝ) ^ (1 / 200 : ℝ) * ((n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4.le hC.le) hA
      _ = 1 * ((n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ)) := by
          ring
      _ ≤ B * ((n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
  linarith

theorem capThree_add_one_gt (n : ℕ) :
    (n : ℝ) ^ (99 / 100 : ℝ) < ((capThree n + 1 : ℕ) : ℝ) := by
  unfold capThree; push_cast; exact Nat.lt_floor_add_one _

/-- `L = n / (cap + 1) ≤ n^{0.01}`. -/
theorem capL_le (hn : 1 ≤ n) : ((n / (capThree n + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc := capThree_add_one_gt n
  have hc0 : (0 : ℝ) < (n : ℝ) ^ (99 / 100 : ℝ) := by positivity
  calc ((n / (capThree n + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((capThree n + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
    _ ≤ (n : ℝ) / (n : ℝ) ^ (99 / 100 : ℝ) := div_le_div_of_nonneg_left hn0.le hc0 hc.le
    _ = (n : ℝ) ^ (1 / 100 : ℝ) := by
        rw [div_eq_iff hc0.ne', rpow_comb hn (show (1 / 100 : ℝ) + 99 / 100 = 1 by norm_num),
          Real.rpow_one]

/-- `ρ = 2L/p ≤ n^{-0.47}`. -/
theorem eventually_rho_le :
    ∀ᶠ n : ℕ in atTop,
      (2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n ≤ (n : ℝ) ^ (-(47 / 100) : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_gt (y := 1 / 100) (by norm_num) 2] with
    n hn h2
  have hL := capL_le hn
  have hp := pThree_gt n
  rw [div_le_iff₀ (pThree_pos n)]
  calc 2 * ((n / (capThree n + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
    _ ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right h2.le (by positivity)
    _ = (n : ℝ) ^ (-(47 / 100) : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) := by
        rw [rpow_comb hn (show (1 / 100 : ℝ) + 1 / 100 = 2 / 100 by norm_num),
          rpow_comb hn (show (-(47 / 100) : ℝ) + 49 / 100 = 2 / 100 by norm_num)]
    _ ≤ (n : ℝ) ^ (-(47 / 100) : ℝ) * pThree n :=
        mul_le_mul_of_nonneg_left hp.le (by positivity)

theorem eventually_rho_nonneg (n : ℕ) :
    0 ≤ (2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n := by positivity

/-- `K_f = (p+1)^L ≤ n^{0.6 n^{0.01}}`. -/
theorem eventually_Kf_le :
    ∀ᶠ n : ℕ in atTop, ((pThree n : ℝ) + 1) ^ (n / (capThree n + 1)) ≤
      (n : ℝ) ^ ((6 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, eventually_pThree_add_one_le (a := 6 / 10) (by norm_num)]
    with n hn hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (pow_le_rpow_nat (by positivity) hp _).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hn1 (mul_le_mul_of_nonneg_left (capL_le hn) (by norm_num))

theorem floor_le_div {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ c) :
    ((⌊δ * n⌋₊ : ℕ) : ℝ) ≤ c * n := by
  have h := Nat.floor_le (mul_nonneg hδ0 (Nat.cast_nonneg n))
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ### Item 1: words of small support -/

theorem card_supp_le (m : ℕ) [NeZero m] (T : ℕ) :
    (univ.filter fun z : Fin n → ZMod m => (univ.filter fun i => z i ≠ 0).card ≤ T).card ≤
      2 ^ n * m ^ T := by
  classical
  have hsub : (univ.filter fun z : Fin n → ZMod m => (univ.filter fun i => z i ≠ 0).card ≤ T) ⊆
      ((univ : Finset (Fin n)).powerset.filter fun U => U.card ≤ T).biUnion fun U =>
        univ.filter fun z : Fin n → ZMod m => ∀ i ∈ univ \ U, z i = (fun _ => (0 : ZMod m)) i := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_powerset]
    refine ⟨univ.filter fun i => z i ≠ 0, ⟨subset_univ _, hz⟩, fun i hi => ?_⟩
    simpa using hi
  refine (card_le_card hsub).trans ?_
  refine card_biUnion_le.trans ?_
  calc ∑ U ∈ (univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ T),
        (univ.filter fun z : Fin n → ZMod m =>
          ∀ i ∈ univ \ U, z i = (fun _ => (0 : ZMod m)) i).card
      ≤ ∑ U ∈ (univ : Finset (Fin n)).powerset.filter (fun U => U.card ≤ T), m ^ T := by
        refine sum_le_sum fun U hU => ?_
        rw [card_agree_on, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have hUn : U.card ≤ n := by simpa using card_le_card (subset_univ U)
        have hUT := (mem_filter.mp hU).2
        exact Nat.pow_le_pow_right (NeZero.pos m) (by omega)
    _ ≤ 2 ^ n * m ^ T := by
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        refine (card_filter_le _ _).trans (le_of_eq ?_)
        rw [card_powerset, card_univ, Fintype.card_fin]

/-! ### Probabilities -/

theorem Pm_nearConst_le (ℓ : ℕ) [NeZero ℓ] (T : ℕ) :
    Pm (n := n) ℓ (NearConst T) ≤ (ℓ : ℝ) * 2 ^ n * (ℓ : ℝ) ^ T / (ℓ : ℝ) ^ n := by
  classical
  unfold Pm
  have h := card_nearConst_le (n := n) ℓ T
  have h' : ((univ.filter fun x : Fin n → ZMod ℓ => NearConst T x).card : ℝ) ≤
      (ℓ : ℝ) * (2 ^ n * (ℓ : ℝ) ^ T) := by exact_mod_cast h
  have hℓ : (0 : ℝ) < (ℓ : ℝ) ^ n := by have := NeZero.pos ℓ; positivity
  rw [div_le_div_iff_of_pos_right hℓ]
  calc _ ≤ (ℓ : ℝ) * (2 ^ n * (ℓ : ℝ) ^ T) := h'
    _ = _ := by ring

theorem Pm_cap_le_choose (p : ℕ) [NeZero p] (cap : ℕ) :
    Pm (n := n) p (CapExceeded cap) ≤
      (p : ℝ) * ((n.choose (cap + 1) : ℝ) / (p : ℝ) ^ (cap + 1)) := by
  classical
  unfold Pm
  have h := card_capExceeded_le (n := n) p cap
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hc : ((univ.filter fun x : Fin n → ZMod p => CapExceeded cap x).card : ℝ) ≤
      (p : ℝ) * ((n.choose (cap + 1) : ℝ) * (p : ℝ) ^ (n - (cap + 1))) := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  refine (le_of_eq_of_le (by rfl) hc).trans ?_
  by_cases hk : cap + 1 ≤ n
  · rw [pow_sub₀ _ hp0.ne' hk]
    apply le_of_eq
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **(11)**: `P(E_p) ≤ n^{1/2 - 0.47 n^{0.99}}` eventually. -/
theorem eventually_Pm_cap_le :
    ∀ᶠ n : ℕ in atTop, Pm (n := n) (pThree n) (CapExceeded (capThree n)) ≤
      (n : ℝ) ^ ((1 / 2 : ℝ) - 47 / 100 * (n : ℝ) ^ (99 / 100 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_gt (y := 1 / 100) (by norm_num)
    (Real.exp 1), eventually_pThree_le (a := 1 / 2) (by norm_num)] with n hn he hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set k := capThree n + 1 with hkdef
  have hk := capThree_add_one_gt n
  rw [← hkdef] at hk
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hpp := pThree_pos n
  have hpg := pThree_gt n
  have h1 : (n.choose k : ℝ) / (pThree n : ℝ) ^ k ≤
      (Real.exp 1 * n / (k * pThree n)) ^ k := by
    have hc := Nat.choose_le_pow_div (α := ℝ) k n
    have hf := factorial_ge_pow_div_exp k
    have hfpos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
    calc (n.choose k : ℝ) / (pThree n : ℝ) ^ k
        ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) / (pThree n : ℝ) ^ k := by gcongr
      _ ≤ ((n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (pThree n : ℝ) ^ k := by gcongr
      _ = (Real.exp 1 * n / (k * pThree n)) ^ k := by
          rw [div_pow, div_pow, mul_pow, mul_pow]
          field_simp
  have h2 : Real.exp 1 * n / (k * pThree n) ≤ (n : ℝ) ^ (-(47 / 100) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hkp : (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) ≤ k * pThree n :=
      mul_le_mul hk.le hpg.le (by positivity) hk0.le
    calc Real.exp 1 * n ≤ (n : ℝ) ^ (1 / 100 : ℝ) * n :=
          mul_le_mul_of_nonneg_right he.le (by positivity)
      _ = (n : ℝ) ^ (101 / 100 : ℝ) := by
          rw [show (n : ℝ) ^ (1 / 100 : ℝ) * n = (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (1 : ℝ) by
            rw [Real.rpow_one]]
          exact rpow_comb hn (by norm_num)
      _ = (n : ℝ) ^ (-(47 / 100) : ℝ) * ((n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ)) := by
          rw [rpow_comb hn (show (99 / 100 : ℝ) + 49 / 100 = 148 / 100 by norm_num),
            rpow_comb hn (show (-(47 / 100) : ℝ) + 148 / 100 = 101 / 100 by norm_num)]
      _ ≤ (n : ℝ) ^ (-(47 / 100) : ℝ) * (k * pThree n) :=
          mul_le_mul_of_nonneg_left hkp (by positivity)
  have h3 : (Real.exp 1 * n / (k * pThree n)) ^ k ≤
      (n : ℝ) ^ (-(47 / 100) * (n : ℝ) ^ (99 / 100 : ℝ)) := by
    refine (pow_le_rpow_nat (by positivity) h2 k).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc Pm (n := n) (pThree n) (CapExceeded (capThree n))
      ≤ (pThree n : ℝ) * ((n.choose k : ℝ) / (pThree n : ℝ) ^ k) := Pm_cap_le_choose _ _
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(47 / 100) * (n : ℝ) ^ (99 / 100 : ℝ)) :=
        mul_le_mul hp (h1.trans h3) (by positivity) (by positivity)
    _ = _ := rpow_comb hn (by ring)

/-- **(11), superpolynomial form.** -/
theorem tendsto_Pm_cap (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K * Pm (n := n) (pThree n) (CapExceeded (capThree n)))
      atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_rpow (1 / 2) (c := 47 / 100) (a := 99 / 100)
    (by norm_num) (by norm_num)) ?_ K
  filter_upwards [eventually_Pm_cap_le] with n hn
  refine ⟨Pm_nonneg _, hn.trans (le_of_eq ?_)⟩
  congr 1; ring

theorem tendsto_Pm_cap_zero :
    Tendsto (fun n : ℕ => Pm (n := n) (pThree n) (CapExceeded (capThree n))) atTop (𝓝 0) := by
  simpa using tendsto_Pm_cap 0

theorem tendsto_one_sub_Pm_cap :
    Tendsto (fun n : ℕ => 1 - Pm (n := n) (pThree n) (CapExceeded (capThree n))) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_Pm_cap_zero

/-! ### Item 5: short supports against `P(E_p)` -/

theorem eventually_short_sum_le {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      ∑ s ∈ range (⌊(n : ℝ) ^ (99 / 100 : ℝ) / 10⌋₊ + 1),
          (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s ≤
        (n : ℝ) ^ (1 + 17 / 100 * (n : ℝ) ^ (99 / 100 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_q_le hB,
    eventually_rpow_gt (y := 1 / 10) (by norm_num) 4] with n hn hq h4
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn1' : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by linarith
  set s0 := ⌊(n : ℝ) ^ (99 / 100 : ℝ) / 10⌋₊ with hs0
  have h99 : (n : ℝ) ^ (99 / 100 : ℝ) ≤ n := by
    calc (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hs0le : (s0 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) / 10 := Nat.floor_le (by positivity)
  have hbase : (n : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ≤ (n : ℝ) ^ (17 / 10 : ℝ) := by
    have hq0 : (0 : ℝ) ≤ ((pThree n * rThree B n : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (n : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ))
        ≤ (n : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h4.le hq hq0 (by positivity)) hn0.le
      _ = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ)) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (17 / 10 : ℝ) := by
          rw [rpow_comb hn1' (show (1 / 10 : ℝ) + 6 / 10 = 7 / 10 by norm_num),
            rpow_comb hn1' (show (1 : ℝ) + 7 / 10 = 17 / 10 by norm_num)]
  have hterm : ∀ s ∈ range (s0 + 1),
      (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s ≤
        (n : ℝ) ^ (17 / 10 * (s0 : ℝ)) := by
    intro s hs
    have hss : s ≤ s0 := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hc : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by
      refine (Nat.choose_le_pow_div (α := ℝ) s n).trans ?_
      exact div_le_self (by positivity) (by exact_mod_cast s.factorial_pos)
    calc (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s
        ≤ (n : ℝ) ^ s * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((n : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ))) ^ s := (mul_pow _ _ _).symm
      _ ≤ (n : ℝ) ^ (17 / 10 * (s : ℝ)) := pow_le_rpow_nat (by positivity) hbase s
      _ ≤ (n : ℝ) ^ (17 / 10 * (s0 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have : (s : ℝ) ≤ s0 := by exact_mod_cast hss
          linarith
  have hs1 : ((s0 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s
      ≤ ∑ _s ∈ range (s0 + 1), (n : ℝ) ^ (17 / 10 * (s0 : ℝ)) := sum_le_sum hterm
    _ = ((s0 + 1 : ℕ) : ℝ) * (n : ℝ) ^ (17 / 10 * (s0 : ℝ)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (17 / 10 * ((n : ℝ) ^ (99 / 100 : ℝ) / 10)) := by
        rw [Real.rpow_one]
        refine mul_le_mul hs1 (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (by positivity) hn0.le
    _ = _ := rpow_comb hn1' (by ring)

/-- **Short supports**: `n^K (∑_{s ≤ s₀} C(n,s) (4q)^s) P(E_p) → 0`. -/
theorem tendsto_short_cap {B : ℝ} (hB : 1 ≤ B) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      ((∑ s ∈ range (⌊(n : ℝ) ^ (99 / 100 : ℝ) / 10⌋₊ + 1),
          (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s) *
        Pm (n := n) (pThree n) (CapExceeded (capThree n)))) atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_rpow (3 / 2) (c := 30 / 100) (a := 99 / 100)
    (by norm_num) (by norm_num)) ?_ K
  filter_upwards [eventually_short_sum_le hB, eventually_Pm_cap_le, eventually_ge_atTop 1] with
    n h1 h2 hn
  refine ⟨mul_nonneg (sum_nonneg fun s _ => by positivity) (Pm_nonneg _), ?_⟩
  calc _ ≤ (n : ℝ) ^ (1 + 17 / 100 * (n : ℝ) ^ (99 / 100 : ℝ)) *
        (n : ℝ) ^ ((1 / 2 : ℝ) - 47 / 100 * (n : ℝ) ^ (99 / 100 : ℝ)) :=
        mul_le_mul h1 h2 (Pm_nonneg _) (by positivity)
    _ = _ := rpow_comb hn (by ring)

/-! ### Item 3: the release error -/

theorem release_core {T : ℕ} (hn : 1 ≤ n) {a b c e f : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a * b ≤ (n : ℝ) ^ c) (hc : 0 ≤ c) (he : 4 ≤ (n : ℝ) ^ e) (hf : (n : ℝ) ^ f ≤ b)
    (hT : (T : ℝ) ≤ n / 400) :
    a * 2 ^ n * a ^ T * (b * 2 ^ n * b ^ T / b ^ n) ≤
      (n : ℝ) ^ (c * (n / 400 + 1) + e * n - f * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb.le
  have h1 : (a * b) ^ (T + 1) ≤ (n : ℝ) ^ (c * (n / 400 + 1)) := by
    refine (pow_le_rpow_nat hab0 hab (T + 1)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : (2 : ℝ) ^ n * 2 ^ n ≤ (n : ℝ) ^ (e * n) := by
    rw [← mul_pow]
    exact pow_le_rpow_nat (by norm_num) (by linarith) n
  have h3 : (b ^ n)⁻¹ ≤ (n : ℝ) ^ (-(f * n)) := inv_pow_le_rpow_nat hn hf n
  have heq : a * 2 ^ n * a ^ T * (b * 2 ^ n * b ^ T / b ^ n) =
      (a * b) ^ (T + 1) * ((2 : ℝ) ^ n * 2 ^ n) * (b ^ n)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [heq]
  calc (a * b) ^ (T + 1) * ((2 : ℝ) ^ n * 2 ^ n) * (b ^ n)⁻¹
      ≤ (n : ℝ) ^ (c * (n / 400 + 1)) * (n : ℝ) ^ (e * n) * (n : ℝ) ^ (-(f * n)) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (inv_nonneg.mpr (pow_nonneg hb.le n)) (by positivity)
    _ = _ := by
        rw [rpow_comb hn rfl, rpow_comb hn rfl]
        ring_nf

theorem tendsto_release_p {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 400)
    (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      ((((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
          ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊) *
        Pm (n := n) (pThree n) (NearConst ⌊δ * n⌋₊))) atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_nat 2 (c := 47 / 100) (by norm_num)) ?_ K
  filter_upwards [eventually_ge_atTop 1, eventually_q_le hB,
    eventually_pThree_le (a := 1 / 2) (by norm_num),
    eventually_rpow_gt (y := 1 / 100) (by norm_num) 4] with n hn hq hp h4
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) ≤ ((pThree n * rThree B n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hQ0 : 0 ≤ ((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
      ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊ := by positivity
  refine ⟨mul_nonneg hQ0 (Pm_nonneg _), ?_⟩
  have hab : ((pThree n * rThree B n : ℕ) : ℝ) * (pThree n : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) := by
    calc ((pThree n * rThree B n : ℕ) : ℝ) * (pThree n : ℝ)
        ≤ (n : ℝ) ^ (6 / 10 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hq hp (Nat.cast_nonneg _) (by positivity)
      _ = _ := rpow_comb hn (by norm_num)
  have hT := floor_le_div (n := n) hδ0.le hδ
  have hcore := release_core (T := ⌊δ * n⌋₊) hn hq0 (pThree_pos n) hab (by norm_num) h4.le
    (pThree_gt n).le (by linarith)
  calc _ ≤ ((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
        ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊ *
          ((pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊ / (pThree n : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (Pm_nearConst_le _ _) hQ0
    _ ≤ _ := hcore
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)

theorem tendsto_release_r {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 400)
    (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      ((((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
          ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊) *
        Pm (n := n) (rThree B n) (NearConst ⌊δ * n⌋₊))) atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_nat 2 (c := 1 / 1000) (by norm_num)) ?_ K
  filter_upwards [eventually_ge_atTop 1, eventually_q_le hB, eventually_rThree_ge hB,
    eventually_rpow_gt (y := 1 / 1000) (by norm_num) 4] with n hn hq hr h4
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) ≤ ((pThree n * rThree B n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) < rThree B n := by exact_mod_cast (rThree_prime B n).pos
  have hQ0 : 0 ≤ ((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
      ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊ := by positivity
  refine ⟨mul_nonneg hQ0 (Pm_nonneg _), ?_⟩
  have hab : ((pThree n * rThree B n : ℕ) : ℝ) * (rThree B n : ℝ) ≤ (n : ℝ) ^ (12 / 10 : ℝ) := by
    calc ((pThree n * rThree B n : ℕ) : ℝ) * (rThree B n : ℝ)
        ≤ (n : ℝ) ^ (6 / 10 : ℝ) * (n : ℝ) ^ (6 / 10 : ℝ) :=
          mul_le_mul hq ((rThree_le_q B n).trans hq) hr0.le (by positivity)
      _ = _ := rpow_comb hn (by norm_num)
  have hT := floor_le_div (n := n) hδ0.le hδ
  have hcore := release_core (T := ⌊δ * n⌋₊) hn hq0 hr0 hab (by norm_num) h4.le hr
    (by linarith)
  calc _ ≤ ((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
        ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊ *
          ((rThree B n : ℝ) * 2 ^ n * (rThree B n : ℝ) ^ ⌊δ * n⌋₊ / (rThree B n : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (Pm_nearConst_le _ _) hQ0
    _ ≤ _ := hcore
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)

/-- **The release error (two primes)**: `n^K |N_q| (P(N_p) + P(N_r)) → 0` for `δ ≤ 1/400`. -/
theorem tendsto_release_two {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 400)
    (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      ((((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
          ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊) *
        (Pm (n := n) (pThree n) (NearConst ⌊δ * n⌋₊) +
          Pm (n := n) (rThree B n) (NearConst ⌊δ * n⌋₊)))) atTop (𝓝 0) := by
  have h := (tendsto_release_p hB hδ0 hδ K).add (tendsto_release_r hB hδ0 hδ K)
  rw [add_zero] at h
  exact h.congr fun n => by ring

/-- **The release error (one prime)**: `n^K |N_p| P(N_p) → 0` for `δ ≤ 1/400`. -/
theorem tendsto_release_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 400) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      (((pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊) *
        Pm (n := n) (pThree n) (NearConst ⌊δ * n⌋₊))) atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_nat 2 (c := 47 / 100) (by norm_num)) ?_ K
  filter_upwards [eventually_ge_atTop 1, eventually_pThree_le (a := 1 / 2) (by norm_num),
    eventually_rpow_gt (y := 1 / 100) (by norm_num) 4] with n hn hp h4
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ pThree n := Nat.cast_nonneg _
  have hQ0 : 0 ≤ (pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊ := by positivity
  refine ⟨mul_nonneg hQ0 (Pm_nonneg _), ?_⟩
  have hab : (pThree n : ℝ) * (pThree n : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
    calc (pThree n : ℝ) * (pThree n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hp hp hp0 (by positivity)
      _ = _ := rpow_comb hn (by norm_num)
  have hT := floor_le_div (n := n) hδ0.le hδ
  have hcore := release_core (T := ⌊δ * n⌋₊) hn hp0 (pThree_pos n) hab (by norm_num) h4.le
    (pThree_gt n).le (by linarith)
  calc _ ≤ (pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊ *
          ((pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊ / (pThree n : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (Pm_nearConst_le _ _) hQ0
    _ ≤ _ := hcore
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)

/-! ### Item 4: nonzero modes -/

theorem mode_core {T : ℕ} (hn : 1 ≤ n) {p q ρ Kf : ℝ}
    (hp : p ≤ (n : ℝ) ^ (1 / 2 : ℝ)) (hq0 : 0 ≤ q) (hq : q ≤ (n : ℝ) ^ (6 / 10 : ℝ))
    (h2 : 2 ≤ (n : ℝ) ^ (1 / 100 : ℝ)) (hK0 : 0 ≤ Kf)
    (hK : Kf ≤ (n : ℝ) ^ ((6 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ))) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (n : ℝ) ^ (-(47 / 100) : ℝ)) (hT : (T : ℝ) ≤ n / 100) :
    p * (2 ^ n * q ^ T) * (Kf * ρ ^ (n - 3 * T)) ≤
      (n : ℝ) ^ (1 / 2 + 1 / 100 * n + 6 / 10 * (n / 100) +
        6 / 10 * (n : ℝ) ^ (1 / 100 : ℝ) - 47 / 100 * (97 / 100 * n)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT3 : 3 * T ≤ n := by
    have : (3 * T : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h2n : (2 : ℝ) ^ n ≤ (n : ℝ) ^ (1 / 100 * (n : ℝ)) := pow_le_rpow_nat (by norm_num) h2 n
  have hqT : q ^ T ≤ (n : ℝ) ^ (6 / 10 * (n / 100 : ℝ)) := by
    refine (pow_le_rpow_nat hq0 hq T).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hn1 (mul_le_mul_of_nonneg_left hT (by norm_num))
  have hρm : ρ ^ (n - 3 * T) ≤ (n : ℝ) ^ (-(47 / 100) * (97 / 100 * n : ℝ)) := by
    refine (pow_le_rpow_nat hρ0 hρ (n - 3 * T)).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    rw [Nat.cast_sub hT3]
    push_cast
    nlinarith
  calc p * (2 ^ n * q ^ T) * (Kf * ρ ^ (n - 3 * T))
      ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 100 * (n : ℝ)) * (n : ℝ) ^ (6 / 10 * (n / 100 :
        ℝ))) *
          ((n : ℝ) ^ ((6 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) *
            (n : ℝ) ^ (-(47 / 100) * (97 / 100 * n : ℝ))) := by
        refine mul_le_mul (mul_le_mul hp (mul_le_mul h2n hqT (by positivity) (by positivity))
          (by positivity) (by positivity)) (mul_le_mul hK hρm (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = _ := by
        rw [rpow_comb hn rfl, rpow_comb hn rfl, rpow_comb hn rfl, rpow_comb hn rfl]
        congr 1; ring

theorem eventually_mode_exp :
    ∀ᶠ n : ℕ in atTop, (1 / 2 + 1 / 100 * n + 6 / 10 * (n / 100) +
        6 / 10 * (n : ℝ) ^ (1 / 100 : ℝ) - 47 / 100 * (97 / 100 * n) : ℝ) ≤
      -(1 / 5 * (n : ℝ) - 1) := by
  filter_upwards [eventually_rpow_le (a' := 1 / 100) (a := 1) (c := 1 / 10) (6 / 10)
    (by norm_num) (by norm_num)] with n h
  rw [Real.rpow_one] at h
  nlinarith

/-- **Nonzero modes (two primes)**. -/
theorem tendsto_mode_two {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100)
    (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      ((pThree n : ℝ) * (2 ^ n * ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊) *
        (((pThree n : ℝ) + 1) ^ (n / (capThree n + 1)) *
          ((2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n) ^ (n - 3 * ⌊δ * n⌋₊))))
      atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_nat 1 (c := 1 / 5) (by norm_num)) ?_ K
  filter_upwards [eventually_ge_atTop 1, eventually_q_le hB,
    eventually_pThree_le (a := 1 / 2) (by norm_num),
    eventually_rpow_gt (y := 1 / 100) (by norm_num) 2, eventually_Kf_le, eventually_rho_le,
    eventually_mode_exp] with n hn hq hp h2 hK hρ hE
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  refine (mode_core hn hp (Nat.cast_nonneg _) hq h2.le (by positivity) hK
    (eventually_rho_nonneg n) hρ ((by have := floor_le_div (n := n) hδ0.le hδ; linarith))).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hn1 hE

/-- **Nonzero modes (one prime)**. -/
theorem tendsto_mode_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
      ((pThree n : ℝ) * (2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊) *
        (((pThree n : ℝ) + 1) ^ (n / (capThree n + 1)) *
          ((2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n) ^ (n - 3 * ⌊δ * n⌋₊))))
      atTop (𝓝 0) := by
  refine tendsto_mul_of_le_rpow (tendsto_lin_nat 1 (c := 1 / 5) (by norm_num)) ?_ K
  filter_upwards [eventually_ge_atTop 1, eventually_pThree_le (a := 1 / 2) (by norm_num),
    eventually_pThree_le (a := 6 / 10) (by norm_num),
    eventually_rpow_gt (y := 1 / 100) (by norm_num) 2, eventually_Kf_le, eventually_rho_le,
    eventually_mode_exp] with n hn hp hp6 h2 hK hρ hE
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  refine (mode_core hn hp (Nat.cast_nonneg _) hp6 h2.le (by positivity) hK
    (eventually_rho_nonneg n) hρ ((by have := floor_le_div (n := n) hδ0.le hδ; linarith))).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hn1 hE

end SharpSingularity
