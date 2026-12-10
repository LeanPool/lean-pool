/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.TypeSum.Words
public import LeanPool.SharpSingularity.TypeSum.FarType
public import LeanPool.SharpSingularity.TypeSum.LargeF0
public import LeanPool.SharpSingularity.TypeSum.TypeCount
public import LeanPool.SharpSingularity.TypeSum.Asymp
public import LeanPool.SharpSingularity.TypeSum.Params
public import LeanPool.SharpSingularity.TypeSum.Occupancy

/-!
# Estimate (7) in degree three

With `w ≡ 1`, `T_k = q^{-n} ∑_t g(x(t)) E_σ ∏ φ_k` and
`T_0 - F_q(g, N_q; 1) = q^{-n} ∑_{t : y(t) ∉ N_q} g(x(t)) E_σ ∏ φ_0`. Every admitted word has a
`δ`-far type (`isFar_twist`) and atoms at most `cap`. Small supports use Lemma 2.1
(`far_word_bound`), large supports the Section 5 bound (`word_bound_three_large`,
`large_F0_le`); grouping words by type (`sum_words_supp_le`) and the support sums
(`small_support_sum`, `large_support_sum`) give `O(e^{-cn})`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex Filter Topology

variable {n : ℕ}

/-! ### The `k = 0` difference as a word sum -/

theorem twPhi_zero_prod {q : ℕ} [NeZero q] (σ : Equiv.Perm (Fin n × Fin 3))
    (t : Fin n → ZMod q × ZMod q) :
    ∏ s : Fin n × Fin 3, twPhi q (0 : ZMod q).val (t s.1) (t (σ s).1) =
      eM q ((fun i => (t i).2) ⬝ᵥ ((pairMat σ).map (Int.cast : ℤ → ZMod q) *ᵥ
        (fun i => (t i).1))) := by
  rw [dotProduct_pairMat, addChar_map_sum]
  refine prod_congr rfl fun s _ => ?_
  simp [twPhi, ZMod.val_zero]

theorem fourier_inner_words {q : ℕ} [NeZero q] (σ : Equiv.Perm (Fin n × Fin 3))
    (g : (Fin n → ZMod q) → ℂ) (Y : (Fin n → ZMod q) → Prop) [DecidablePred Y] :
    ∑ y ∈ univ.filter Y, ∑ x, g x * eM q (y ⬝ᵥ ((pairMat σ).map (Int.cast : ℤ → ZMod q) *ᵥ x)) =
      ∑ t : Fin n → ZMod q × ZMod q, (if Y (fun i => (t i).2) then g (fun i => (t i).1) else 0) *
        ∏ s : Fin n × Fin 3, twPhi q (0 : ZMod q).val (t s.1) (t (σ s).1) := by
  symm
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ZMod q) (fun _ => ZMod q)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with hY
  · refine sum_congr rfl fun x _ => ?_
    rw [twPhi_zero_prod]
    simp [Equiv.arrowProdEquivProdArrow, hY]
  · refine sum_eq_zero fun x _ => ?_
    simp [Equiv.arrowProdEquivProdArrow, hY]

open Classical in
theorem twist_zero_sub_fourier_eq {q : ℕ} [NeZero q] (g : (Fin n → ZMod q) → ℂ)
    (Y : (Fin n → ZMod q) → Prop) :
    twistForm n 3 q g (fun _ => 1) 0 - fourierForm n 3 q g Y (fun _ => 1) =
      ((q : ℂ) ^ n)⁻¹ * ∑ t : Fin n → ZMod q × ZMod q,
        (if Y (fun i => (t i).2) then 0 else g (fun i => (t i).1)) *
          pairExpC n 3 (fun σ => ∏ s : Fin n × Fin 3,
            twPhi q (0 : ZMod q).val (t s.1) (t (σ s).1)) := by
  classical
  rw [twistForm_one_eq]
  unfold fourierForm
  simp_rw [ofReal_one, one_mul]
  simp_rw [fourier_inner_words]
  rw [pairExpC_const_mul, pairExpC_sum]
  simp_rw [pairExpC_const_mul]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- `‖E_σ f‖ = ‖∑_σ f‖ / #pairings`. -/
theorem norm_pairExpC (d : ℕ) (f : Equiv.Perm (Fin n × Fin d) → ℂ) :
    ‖pairExpC n d f‖ = ‖∑ σ ∈ pairings n d, f σ‖ / (pairings n d).card := by
  unfold pairExpC
  rw [norm_div, Complex.norm_natCast]

/-! ### Summation over admitted words -/

/-- The type factor `e (e√3)^{|supp t|} ∏ n_a! / N!` of a word. -/
noncomputable def typeFac {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} (t : Fin N → Λ) : ℝ :=
  Real.exp 1 * (Real.exp 1 * Real.sqrt 3) ^ (univ.filter fun a => cnt t a ≠ 0).card *
    ((∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ))

theorem typeFac_nonneg {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ} (t : Fin N → Λ) :
    0 ≤ typeFac t := by
  unfold typeFac; positivity

/-- Words weighted by `‖g‖ ≤ 1`, vanishing off the admitted set, with per-word bounds
`q^N typeFac(t) h(|supp t|)`, sum to at most `e ∑_k (M N)^k/(k!)² (e√3)^k h(k)`. -/
theorem sum_admitted_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N q : ℕ} (hq : 0 < q)
    (Adm : (Fin N → Λ) → Prop) (gw F : (Fin N → Λ) → ℂ) (hg : ∀ t, ‖gw t‖ ≤ 1)
    (hg0 : ∀ t, ¬ Adm t → gw t = 0) (h : ℕ → ℝ) (hh : ∀ k, 0 ≤ h k)
    (hF : ∀ t, Adm t → ‖F t‖ ≤ (q : ℝ) ^ N * typeFac t * h (univ.filter fun a =>
      cnt t a ≠ 0).card) :
    ‖((q : ℂ) ^ N)⁻¹ * ∑ t, gw t * F t‖ ≤
      Real.exp 1 * ∑ k ∈ range (N + 1), ((Fintype.card Λ : ℝ) * N) ^ k / ((k.factorial : ℝ) ^ 2) *
        ((Real.exp 1 * Real.sqrt 3) ^ k * h k) := by
  have hq' : (0 : ℝ) < (q : ℝ) ^ N := by positivity
  have hterm : ∀ t, ‖gw t * F t‖ ≤ (q : ℝ) ^ N * (typeFac t * h (univ.filter fun a =>
    cnt t a ≠ 0).card) := by
    intro t
    by_cases hA : Adm t
    · rw [norm_mul]
      calc ‖gw t‖ * ‖F t‖ ≤ 1 * ‖F t‖ := mul_le_mul_of_nonneg_right (hg t) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul, ← mul_assoc]; exact hF t hA
    · rw [hg0 t hA, zero_mul, norm_zero]
      exact mul_nonneg hq'.le (mul_nonneg (typeFac_nonneg t) (hh _))
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hq']
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => hterm t).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hq'.le
  have := sum_words_supp_le (Λ := Λ) (N := N)
    (fun k => (Real.exp 1 * Real.sqrt 3) ^ k * h k) (fun k => mul_nonneg (by positivity) (hh k))
  calc ∑ t, typeFac t * h (univ.filter fun a => cnt t a ≠ 0).card
      = Real.exp 1 * ∑ t : Fin N → Λ, (∏ a, ((cnt t a).factorial : ℝ)) / (N.factorial : ℝ) *
          ((Real.exp 1 * Real.sqrt 3) ^ (univ.filter fun a => cnt t a ≠ 0).card *
            h (univ.filter fun a => cnt t a ≠ 0).card) := by
        rw [mul_sum]; refine sum_congr rfl fun t _ => ?_; unfold typeFac; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos 1).le

/-- The support-profile function: Lemma 2.1 below `n / log n`, Section 5 above. -/
noncomputable def supProf (n : ℕ) (s2 E : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) ≤ n / Real.log n then (1 - s2) ^ ((n : ℝ) / 2) else E ^ k

theorem supProf_nonneg (n : ℕ) {s2 E : ℝ} (hs : s2 ≤ 1) (hE : 0 ≤ E) (k : ℕ) :
    0 ≤ supProf n s2 E k := by
  unfold supProf
  split_ifs
  · exact Real.rpow_nonneg (by linarith) _
  · exact pow_nonneg hE _

/-- **The summed bound is exponentially small.** -/
theorem support_profile_sum {A D η j s2 : ℝ} (hA : 0 < A) (hD : 0 < D) (hη : 0 < η)
    (hs0 : 0 < s2) (hs1 : s2 < 1) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, 0 ≤ M → M ≤ A * n →
      Real.exp 1 * ∑ k ∈ range (n + 1), (M * n) ^ k / ((k.factorial : ℝ) ^ 2) *
        ((Real.exp 1 * Real.sqrt 3) ^ k *
          supProf n s2 (D * Real.log n ^ j * (n : ℝ) ^ (-η)) k) ≤
        2 * Real.exp 1 * Real.exp (-(c * n)) := by
  set A' := A * (Real.exp 1 * Real.sqrt 3) with hA'
  have hA'0 : 0 < A' := by positivity
  set c0 := -Real.log (1 - s2) / 4 with hc0
  have hlog : Real.log (1 - s2) < 0 := Real.log_neg (by linarith) (by linarith)
  have hc00 : 0 < c0 := by rw [hc0]; linarith
  obtain ⟨c1, hc1, hlarge⟩ := large_support_sum (A := A') (D := D) (η := η) (j := j) hA'0 hD hη
  refine ⟨min c0 c1, lt_min hc00 hc1, ?_⟩
  filter_upwards [small_support_sum hA'0 hc00, hlarge, eventually_ge_atTop 1] with n hsm hlg hn1
    M hM0 hMA
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- termwise comparison `(M n)^k (e√3)^k ≤ (A' n²)^k`
  have hbase : ∀ k : ℕ, (M * n) ^ k * (Real.exp 1 * Real.sqrt 3) ^ k ≤ (A' * (n : ℝ) ^ 2) ^ k := by
    intro k
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [hA']
    have : M * n ≤ A * n * n := mul_le_mul_of_nonneg_right hMA hn0
    have he : 0 ≤ Real.exp 1 * Real.sqrt 3 := by positivity
    nlinarith
  set E := D * Real.log n ^ j * (n : ℝ) ^ (-η)
  rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun k : ℕ => (k : ℝ) ≤ n / Real.log n)]
  have hS : ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n / Real.log n),
      (M * n) ^ k / ((k.factorial : ℝ) ^ 2) * ((Real.exp 1 * Real.sqrt 3) ^ k * supProf n s2 E k) ≤
        (1 - s2) ^ ((n : ℝ) / 2) * Real.exp (c0 * n) := by
    calc _ ≤ ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ n / Real.log n),
          (1 - s2) ^ ((n : ℝ) / 2) * ((A' * (n : ℝ) ^ 2) ^ k / ((k.factorial : ℝ) ^ 2)) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := (mem_filter.mp hk).2
          simp only [supProf, hk', ↓reduceIte]
          have hf : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
          have hr : 0 ≤ (1 - s2) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
          simp only [div_mul_eq_mul_div, mul_div_assoc']
          rw [div_le_div_iff_of_pos_right hf]
          calc (M * n) ^ k * ((Real.exp 1 * Real.sqrt 3) ^ k * (1 - s2) ^ ((n : ℝ) / 2))
              = (1 - s2) ^ ((n : ℝ) / 2) * ((M * n) ^ k * (Real.exp 1 * Real.sqrt 3) ^ k) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hbase k) hr
      _ = (1 - s2) ^ ((n : ℝ) / 2) * ∑ k ∈ (range (n + 1)).filter
            (fun k : ℕ => (k : ℝ) ≤ n / Real.log n), (A' * (n : ℝ) ^ 2) ^ k / ((k.factorial : ℝ) ^
              2) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsm (Real.rpow_nonneg (by linarith) _)
  have hL : ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ n / Real.log n),
      (M * n) ^ k / ((k.factorial : ℝ) ^ 2) * ((Real.exp 1 * Real.sqrt 3) ^ k * supProf n s2 E k) ≤
        Real.exp (-(c1 * n)) := by
    refine le_trans ?_ hlg
    rw [show ((range (n + 1)).filter fun k : ℕ => ¬ (k : ℝ) ≤ n / Real.log n) =
      (range (n + 1)).filter (fun k : ℕ => n / Real.log n < (k : ℝ)) by
        ext k; simp [not_le]]
    refine sum_le_sum fun k hk => ?_
    have hk' := (mem_filter.mp hk).2
    have hnot : ¬ (k : ℝ) ≤ n / Real.log n := not_le.mpr hk'
    simp only [supProf, hnot, ↓reduceIte]
    have hf : (0 : ℝ) < (k.factorial : ℝ) ^ 2 := by positivity
    have hE0 : 0 ≤ E ^ k := by
      have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      exact pow_nonneg (mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hl _))
        (Real.rpow_nonneg hn0 _)) k
    simp only [div_mul_eq_mul_div]
    rw [div_le_div_iff_of_pos_right hf]
    calc (M * n) ^ k * ((Real.exp 1 * Real.sqrt 3) ^ k * E ^ k)
        = ((M * n) ^ k * (Real.exp 1 * Real.sqrt 3) ^ k) * E ^ k := by ring
      _ ≤ (A' * (n : ℝ) ^ 2) ^ k * E ^ k := mul_le_mul_of_nonneg_right (hbase k) hE0
  -- combine
  have hsmall : (1 - s2) ^ ((n : ℝ) / 2) * Real.exp (c0 * n) ≤ Real.exp (-(min c0 c1 * n)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : Real.log (1 - s2) * (n / 2) + c0 * n = -(c0 * n) := by rw [hc0]; ring
    rw [this]
    have := min_le_left c0 c1
    nlinarith
  have hlarge' : Real.exp (-(c1 * n)) ≤ Real.exp (-(min c0 c1 * n)) := by
    refine Real.exp_le_exp.mpr ?_
    have := min_le_right c0 c1
    nlinarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [hS, hL, hsmall, hlarge']

/-! ### Per-word bounds for admitted words -/

theorem rpow_third_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : Even (n * 3)) :
    (a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ)) ^ (n * 3 / 2) = a ^ ((n : ℝ) / 2) * b ^ ((n : ℝ) / 2) := by
  have h2 : 2 * (n * 3 / 2) = n * 3 := Nat.two_mul_div_two_of_even hn
  have hm : ((n * 3 / 2 : ℕ) : ℝ) = 3 * n / 2 := by
    have : (2 : ℝ) * ((n * 3 / 2 : ℕ) : ℝ) = n * 3 := by exact_mod_cast h2
    linarith
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (b ^ (1 / 3 : ℝ)), ← Real.rpow_mul ha,
    ← Real.rpow_mul hb, hm]
  congr 2 <;> ring

theorem card_sq_rpow (q : ℕ) [NeZero q] :
    (Fintype.card (ZMod q × ZMod q) : ℝ) ^ ((n : ℝ) / 2) = (q : ℝ) ^ n := by
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq, ← Real.rpow_natCast (q : ℝ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- **Small supports: Lemma 2.1 for an admitted word.** -/
theorem small_word_bound {p r : ℕ} [NeZero (p * r)] (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hn0 : 0 < n) (hn : Even (n * 3)) (k : ZMod (p * r))
    (t : Fin n → ZMod (p * r) × ZMod (p * r)) {T : ℕ}
    (hxp : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod p))
    (hxr : ¬ NearConst T (fun i => ((t i).1).cast : Fin n → ZMod r))
    (hy : k = 0 → ¬ NearConst T (fun i => (t i).2)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδT : δ * n < T + 1) :
    ‖pairExpC n 3 (fun σ => ∏ s : Fin n × Fin 3, twPhi (p * r) k.val (t s.1) (t (σ s).1))‖ ≤
      ((p * r : ℕ) : ℝ) ^ n * typeFac t * (1 - (δ / 1000) ^ 2) ^ ((n : ℝ) / 2) := by
  have h := far_word_bound (d := 3) (by norm_num) hn0 hn
    (Equiv.ofBijective _ (twEmb_bijective (p * r) k.val)) (isBichar_twW (p * r) k.val)
    (twPhi (p * r) k.val) (twW_emb (p * r) k.val) t hδ0 hδ1
    (isFar_twist hp hr hpr hp2 hr2 k hn0 t hxp hxr hy hδT)
  have hmin : min (2 * (1 / ((3 : ℕ) : ℝ))) (1 - 2 * (1 / ((3 : ℕ) : ℝ))) = 1 / 3 := by
    norm_num [min_def]
  have hs : 0 ≤ 1 - (δ / 1000) ^ 2 := by nlinarith
  rw [hmin, show (1 / ((3 : ℕ) : ℝ)) = 1 / 3 by norm_num,
    rpow_third_pow hs (Nat.cast_nonneg _) hn, card_sq_rpow] at h
  refine h.trans (le_of_eq ?_)
  unfold typeFac
  push_cast
  ring

/-- **Large supports: the Section 5 bound for a word with atoms at most `cap`.** -/
theorem large_word_bound {q : ℕ} [NeZero q] (hn0 : 0 < n) (hn : Even (n * 3)) (k : ZMod q)
    (t : Fin n → ZMod q × ZMod q) (ℓ0 cap : ℕ) (hcapt : ∀ a, cnt t a ≤ cap) {A : ℝ}
    (hA : 0 < A) (hM : (Fintype.card (ZMod q × ZMod q) : ℝ) ≤ A * n)
    (hcapN : (cap : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ)) (hℓ0 : (ℓ0 : ℝ) ≤ Real.log n ^ 2)
    (hlog : 1 ≤ Real.log n)
    (hk : (n : ℝ) / Real.log n < (univ.filter fun a => cnt t a ≠ 0).card)
    (hℓk : 4 * n ≤ ℓ0 * (univ.filter fun a => cnt t a ≠ 0).card)
    (hθk : 12 * (n : ℝ) ≤ (univ.filter fun a => cnt t a ≠ 0).card * Real.log n ^ 2) :
    ‖pairExpC n 3 (fun σ => ∏ s : Fin n × Fin 3, twPhi q k.val (t s.1) (t (σ s).1))‖ ≤
      (q : ℝ) ^ n * typeFac t *
        ((2 * Real.sqrt A) ^ (1 / 6 : ℝ) * Real.log n ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 1200 : ℝ))) ^
          (univ.filter fun a => cnt t a ≠ 0).card := by
  rw [norm_pairExpC]
  refine (word_bound_three_large hn0 hn (Equiv.ofBijective _ (twEmb_bijective q k.val))
    (isBichar_twW q k.val) (twPhi q k.val) (twW_emb q k.val) t ℓ0 cap hcapt).trans ?_
  rw [card_sq_rpow]
  have hF := large_F0_le t ℓ0 cap hA hM hcapt hcapN hℓ0 hlog hk hℓk hθk
  have hfac : 0 ≤ (q : ℝ) ^ n * typeFac t := mul_nonneg (by positivity) (typeFac_nonneg t)
  calc (q : ℝ) ^ n * (Real.exp 1 * (Real.exp 1 * Real.sqrt 3) ^
          (univ.filter fun a => cnt t a ≠ 0).card *
          ((∏ a, ((cnt t a).factorial : ℝ)) / (n.factorial : ℝ))) * _
      = (q : ℝ) ^ n * typeFac t * _ := by unfold typeFac; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF hfac

/-! ### Gate facts -/

theorem cnt_le_cap_of_gate {p r : ℕ} {cap : ℕ} (t : Fin n → ZMod (p * r) × ZMod (p * r))
    (h : ¬ CapExceeded cap (fun i => ((t i).1).cast : Fin n → ZMod p)) (a : ZMod (p * r) × ZMod (p
      * r)) :
    cnt t a ≤ cap := by
  unfold CapExceeded at h
  push Not at h
  have h1 := h ((a.1).cast : ZMod p)
  rw [ncard_eq_card_filter] at h1
  refine le_trans (card_le_card ?_) h1
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  rw [hi]

/-- The degree-three cap. -/
noncomputable def capThree (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊

/-- The light-label threshold `⌊log² n⌋`. -/
noncomputable def lightThree (n : ℕ) : ℕ := ⌊Real.log n ^ 2⌋₊

/-- For large `n`: the numerical side conditions of the large-support bound. -/
theorem eventually_large_conditions :
    ∀ᶠ n : ℕ in atTop, 12 ≤ Real.log n ∧ ∀ k : ℕ, (n : ℝ) / Real.log n < k →
      4 * n ≤ lightThree n * k ∧ 12 * (n : ℝ) ≤ k * Real.log n ^ 2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 12, eventually_ge_atTop 1] with n hl hn
  refine ⟨hl, fun k hk => ?_⟩
  have hl0 : 0 < Real.log n := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hl0] at hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · -- `⌊log² n⌋ k ≥ (log² n - 1) k ≥ (log n - 1/log n) n ≥ 4 n`
    have hfl : Real.log n ^ 2 - 1 ≤ (lightThree n : ℝ) := by
      unfold lightThree
      have := Nat.lt_floor_add_one (Real.log n ^ 2)
      linarith
    have : (4 : ℝ) * n ≤ (lightThree n : ℝ) * k := by
      have h1 : (Real.log n ^ 2 - 1) * k ≤ (lightThree n : ℝ) * k :=
        mul_le_mul_of_nonneg_right hfl hk0
      have hL1 : 0 ≤ Real.log n ^ 2 - 1 := by nlinarith
      have hA : (Real.log n ^ 2 - 1) * n ≤ (Real.log n ^ 2 - 1) * (k * Real.log n) :=
        mul_le_mul_of_nonneg_left hk.le hL1
      have hB : 4 * n * Real.log n ≤ (Real.log n ^ 2 - 1) * n := by
        have h0 : 0 ≤ Real.log n ^ 2 - 1 - 4 * Real.log n := by nlinarith
        nlinarith [mul_nonneg h0 hn'.le]
      have hC : 4 * n * Real.log n ≤ ((Real.log n ^ 2 - 1) * k) * Real.log n := by
        have : (Real.log n ^ 2 - 1) * (k * Real.log n) = ((Real.log n ^ 2 - 1) * k) * Real.log n
          := by
          ring
        linarith
      have h3 : 4 * n ≤ (Real.log n ^ 2 - 1) * k := le_of_mul_le_mul_right hC hl0
      linarith
    exact_mod_cast this
  · nlinarith

/-! ### Estimate (7) -/

open Classical in
/-- The admitted word sum at a fixed `n`, bounded by the support profile. -/
theorem admitted_sum_bound {p r : ℕ} [NeZero (p * r)] (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hn1 : 1 ≤ n) (hn : Even (n * 3)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {A : ℝ} (hA : 0 < A)
    (hM : (Fintype.card (ZMod (p * r) × ZMod (p * r)) : ℝ) ≤ A * n) (hlog : 12 ≤ Real.log n)
    (hcond : ∀ k : ℕ, (n : ℝ) / Real.log n < k →
      4 * n ≤ lightThree n * k ∧ 12 * (n : ℝ) ≤ k * Real.log n ^ 2)
    (kk : ZMod (p * r)) (Adm : (Fin n → ZMod (p * r) × ZMod (p * r)) → Prop)
    (gw : (Fin n → ZMod (p * r) × ZMod (p * r)) → ℂ) (hg : ∀ t, ‖gw t‖ ≤ 1)
    (hg0 : ∀ t, ¬ Adm t → gw t = 0)
    (hAdm : ∀ t, Adm t →
      (¬ NearConst ⌊δ * n⌋₊ (fun i => ((t i).1).cast : Fin n → ZMod p) ∧
        ¬ CapExceeded (capThree n) (fun i => ((t i).1).cast : Fin n → ZMod p)) ∧
      ¬ NearConst ⌊δ * n⌋₊ (fun i => ((t i).1).cast : Fin n → ZMod r) ∧
      (kk = 0 → ¬ NearConst ⌊δ * n⌋₊ (fun i => (t i).2))) :
    ‖(((p * r : ℕ) : ℂ) ^ n)⁻¹ * ∑ t, gw t *
        pairExpC n 3 (fun σ => ∏ s : Fin n × Fin 3, twPhi (p * r) kk.val (t s.1) (t (σ s).1))‖ ≤
      Real.exp 1 * ∑ k ∈ range (n + 1),
        ((Fintype.card (ZMod (p * r) × ZMod (p * r)) : ℝ) * n) ^ k / ((k.factorial : ℝ) ^ 2) *
          ((Real.exp 1 * Real.sqrt 3) ^ k * supProf n ((δ / 1000) ^ 2)
            ((2 * Real.sqrt A) ^ (1 / 6 : ℝ) * Real.log n ^ (1 / 2 : ℝ) *
              (n : ℝ) ^ (-(1 / 1200 : ℝ))) k) := by
  have hn0 : 0 < n := hn1
  have hl0 : 0 < Real.log n := by linarith
  have hE : 0 ≤ (2 * Real.sqrt A) ^ (1 / 6 : ℝ) * Real.log n ^ (1 / 2 : ℝ) *
      (n : ℝ) ^ (-(1 / 1200 : ℝ)) := by
    have := Real.rpow_nonneg hl0.le (1 / 2 : ℝ)
    positivity
  have hs1 : (δ / 1000) ^ 2 ≤ 1 := by nlinarith
  refine sum_admitted_le (NeZero.pos (p * r)) Adm gw _ hg hg0 _ (supProf_nonneg n hs1 hE) ?_
  intro t ht
  obtain ⟨⟨hxp, hcp⟩, hxr, hy⟩ := hAdm t ht
  by_cases hsupp : ((univ.filter fun a => cnt t a ≠ 0).card : ℝ) ≤ n / Real.log n
  · simp only [supProf, hsupp, ↓reduceIte]
    exact small_word_bound hp hr hpr hp2 hr2 hn0 hn kk t hxp hxr hy hδ0 hδ1
      (Nat.lt_floor_add_one _)
  · simp only [supProf, hsupp, ↓reduceIte]
    have hk := not_le.mp hsupp
    obtain ⟨h4, h12⟩ := hcond _ hk
    exact large_word_bound hn0 hn kk t (lightThree n) (capThree n) (cnt_le_cap_of_gate t hcp)
      hA hM (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by linarith) hk h4 h12

theorem card_le_of_q_le {q : ℕ} [NeZero q] {B : ℝ} {n : ℕ} (hq : (q : ℝ) ≤ 20 * B * Real.sqrt n) :
    (Fintype.card (ZMod q × ZMod q) : ℝ) ≤ 400 * B ^ 2 * n := by
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have : (q : ℝ) * q ≤ (20 * B * Real.sqrt n) * (20 * B * Real.sqrt n) :=
    mul_self_le_mul_self hq0 hq
  nlinarith

open Classical in
/-- **Estimate (7) in degree three**, with `w ≡ 1`, the Bertrand moduli and the cap
`⌊n^{0.99}⌋`. -/
theorem fourier7_three {B δ : ℝ} (hB : 1 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > 0, ∃ C : ℝ, ∀ᶠ n in evenAtTop 3, ∀ [NeZero (pThree n * rThree B n)],
      (∀ k : ZMod (pThree n * rThree B n), k ≠ 0 →
        ‖twistForm n 3 (pThree n * rThree B n)
            (gateFun (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n)) (fun _ => 1) k‖ ≤
          C * Real.exp (-(c * n))) ∧
      ‖twistForm n 3 (pThree n * rThree B n)
            (gateFun (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n)) (fun _ => 1) 0 -
          fourierForm n 3 (pThree n * rThree B n)
            (gateFun (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n))
            (NearConst ⌊δ * n⌋₊) (fun _ => 1)‖ ≤ C * Real.exp (-(c * n)) := by
  set A : ℝ := 400 * B ^ 2 with hAdef
  have hA : 0 < A := by positivity
  have hs0 : 0 < (δ / 1000) ^ 2 := by positivity
  have hs1 : (δ / 1000) ^ 2 < 1 := by nlinarith
  obtain ⟨c, hc, hev⟩ := support_profile_sum (A := A) (D := (2 * Real.sqrt A) ^ (1 / 6 : ℝ))
    (η := 1 / 1200) (j := 1 / 2) hA (by positivity) (by norm_num) hs0 hs1
  refine ⟨c, hc, 2 * Real.exp 1, ?_⟩
  have hev3 : ∀ᶠ n in evenAtTop 3, Even (n * 3) :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hle : evenAtTop 3 ≤ atTop := inf_le_left
  filter_upwards [hev3, hle hev, hle (eventually_three_lt_rThree_lt_pThree hB),
    hle eventually_large_conditions, hle (eventually_ge_atTop 1)] with n hn hS hpr hL hn1
  intro inst
  obtain ⟨hr3, hrp⟩ := hpr
  obtain ⟨hlog, hcond⟩ := hL
  have hp := pThree_prime n
  have hr := rThree_prime B n
  have hp2 : pThree n ≠ 2 := by omega
  have hr2 : rThree B n ≠ 2 := by omega
  have hpr' : pThree n ≠ rThree B n := by omega
  have hM := card_le_of_q_le (pThree_mul_rThree_le hB hn1)
  have hM' : (Fintype.card (ZMod (pThree n * rThree B n) × ZMod (pThree n * rThree B n)) : ℝ) ≤
      A * n := hM
  have hS' := hS _ (Nat.cast_nonneg _) hM'
  constructor
  · intro k _
    rw [twistForm_one_eq]
    refine (admitted_sum_bound hp hr hpr' hp2 hr2 hn1 hn hδ0 hδ1 hA hM' hlog hcond k
      (fun t => witnessGate (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n) (fun i => (t i).1))
      (fun t => gateFun (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n) (fun i => (t i).1))
      (fun t => ?_) (fun t ht => ?_) (fun t ht => ?_)).trans ?_
    · unfold gateFun; split_ifs <;> simp
    · unfold gateFun; simp only [ht, ↓reduceIte]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := ht
      refine ⟨⟨h1, h2⟩, h3, fun hk0 => absurd hk0 ‹k ≠ 0›⟩
    · exact hS'
  · rw [twist_zero_sub_fourier_eq]
    refine (admitted_sum_bound hp hr hpr' hp2 hr2 hn1 hn hδ0 hδ1 hA hM' hlog hcond 0
      (fun t => witnessGate (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n) (fun i => (t i).1) ∧
        ¬ NearConst ⌊δ * n⌋₊ (fun i => (t i).2))
      (fun t => if NearConst ⌊δ * n⌋₊ (fun i => (t i).2) then 0 else
        gateFun (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n) (fun i => (t i).1))
      (fun t => ?_) (fun t ht => ?_) (fun t ht => ?_)).trans ?_
    · unfold gateFun; split_ifs <;> simp
    · unfold gateFun
      rw [not_and_or] at ht
      rcases ht with ht | ht
      · split_ifs <;> simp_all
      · simp only [not_not] at ht; simp [ht]
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
      exact ⟨⟨h1, h2⟩, h3, fun _ => h4⟩
    · exact hS'

end SharpSingularity
