/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.ReductionB
public import LeanPool.SharpSingularity.NearDual.Case2Sum
public import LeanPool.SharpSingularity.NearDual.Case1
public import LeanPool.SharpSingularity.NearDual.Release
public import LeanPool.SharpSingularity.NearDual.Small
public import LeanPool.SharpSingularity.NearDual.Far5

/-!
# Theorem 1.1 in degree three

We assemble estimates (5), (6) and (7) of Proposition 1.4 for `d = 3`, with the Bertrand
moduli `p = pThree n`, `r = rThree B n`, the cap `⌊n^{0.99}⌋` and `w ≡ 1`, and `δ` chosen after
`B`. The near-dual sums are reduced (`NearReduce`) to per-support quantities which are split
into short supports (`|S| ≤ s₀`), case one (`|S| ≤ 20(|Z| + |H|)`, Lemma 4.1 and the local
transfer (10)) and case two (deterministic counting with (13)).
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology Matrix Complex

variable {n : ℕ}

/-! ### Generic helpers -/

/-- Splitting a nonnegative sum over supports `1 ≤ |S| ≤ T` into short supports, case one
(as an `if` inside the sum) and case two. -/
theorem sum_supports_split (F : Finset (Fin n) → ℝ) (hF : ∀ S, 0 ≤ F S) (T s0 : ℕ)
    (C D : Finset (Fin n) → Prop) [DecidablePred C] [DecidablePred D] (hCD : ∀ S, ¬ C S ↔ D S) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), F S ≤
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ s0), F S +
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
        (if C S then F S else 0) +
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T ∧ D S), F S := by
  simp only [sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have := hF S
  have := hCD S
  split_ifs <;> first | linarith | omega | (exfalso; tauto)

/-- `‖E F - c‖ ≤ E ‖F - c‖` when there are pairings. -/
theorem norm_pairExpC_sub_const_le {d : ℕ} (hcard : 0 < (pairings n d).card)
    (F : Equiv.Perm (Fin n × Fin d) → ℂ) (c : ℂ) :
    ‖pairExpC n d F - c‖ ≤ pairExp n d (fun σ => ‖F σ - c‖) := by
  unfold pairExpC pairExp
  have hc : (0 : ℝ) < (pairings n d).card := by exact_mod_cast hcard
  have hc' : ((pairings n d).card : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  have : (∑ σ ∈ pairings n d, F σ) / (pairings n d).card - c =
      (∑ σ ∈ pairings n d, (F σ - c)) / (pairings n d).card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [this, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) hc.le

theorem pairings_card_pos {d : ℕ} (h : Even (n * d)) : 0 < (pairings n d).card := by
  rw [card_pairings]; exact pairCount_pos h

/-- Short supports: `∑_{1 ≤ |S| ≤ s₀} g(|S|) ≤ ∑_{s ≤ s₀} C(n,s) g(s)`. -/
theorem sum_short_le (g : ℕ → ℝ) (hg : ∀ s, 0 ≤ g s) (s0 : ℕ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ s0), g S.card ≤
      ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * g s := by
  rw [sum_by_card (fun s => 1 ≤ s ∧ s ≤ s0) (fun S => g S.card) ((range (s0 + 1)).filter
    (fun s => 1 ≤ s)) (fun s => by simp [and_comm])]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
    sum_nonneg fun S _ => hg _).trans (le_of_eq (sum_congr rfl fun s _ => ?_))
  rw [sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], sum_const, card_filter_card_eq,
    nsmul_eq_mul]

theorem tendsto_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (C : ℝ) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K * (C * Real.exp (-(c * n)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp h1).const_mul (C / c ^ K)
  rw [mul_zero] at h0
  refine h0.congr fun n => ?_
  simp only [Function.comp]
  field_simp
  ring

theorem pairExp_const_le {d : ℕ} (c : ℝ) (hc : 0 ≤ c) : pairExp n d (fun _ => c) ≤ c := by
  unfold pairExp
  rw [sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (pairings n d).card with h0 | hpos
  · rw [h0]; simpa using hc
  · have : (0 : ℝ) < (pairings n d).card := by exact_mod_cast hpos
    rw [mul_div_cancel_left₀ _ this.ne']

theorem W2_nonneg (A : Matrix (Fin n) (Fin n) ℤ) {p : ℕ} [NeZero p] (r : ℕ) [NeZero r]
    (α : ZMod p) (f : (Fin n → ZMod p) → ℝ) (S : Finset (Fin n)) : 0 ≤ W2 A r α f S := by
  unfold W2; positivity

theorem W1_nonneg (A : Matrix (Fin n) (Fin n) ℤ) {p : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℝ) (S : Finset (Fin n)) : 0 ≤ W1 A f S := by
  unfold W1; positivity

theorem card_wsupp_le (m : ℕ) [NeZero m] (T : ℕ) :
    ((univ.filter fun z : Fin n → ZMod m => (wsupp z).card ≤ T).card : ℝ) ≤
      2 ^ n * (m : ℝ) ^ T := by
  exact_mod_cast card_supp_le m T

/-! ### Estimate (6): the pointwise near-dual bound -/

section six

variable {p r cap T s0 : ℕ} [NeZero p] [NeZero r] [NeZero (p * r)]

omit [NeZero (p * r)] in
/-- Short supports at two primes. -/
theorem short_two_le (hp : p.Prime) {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ)
    {α : ZMod p} (hα : α ≠ 0) (hsT : s0 ≤ T) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ s0),
        W2 (pairMat σ) r α (capOff cap) S ≤
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), stopF p r 4 σ S +
        Pm p (CapExceeded (n := n) cap) *
          ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r : ℕ) : ℝ)) ^ s := by
  have hA := isDeg3_pairMat hσ
  have hPm := Pm_nonneg (ℓ := p) (CapExceeded (n := n) cap)
  have hW : ∀ S, W2 (pairMat σ) r α (capOff cap) S ≤
      stopF p r 4 σ S + Pm p (CapExceeded (n := n) cap) * (4 * ((p * r : ℕ) : ℝ)) ^ S.card := by
    intro S
    have h := W2_le hA (r := r) hp hα (capOff cap) zero_le_one hPm
      (fun v => by simpa using norm_fhat_capOff_le_prob (p := p) cap v) S
    refine h.trans (le_of_eq ?_)
    unfold stopF
    rw [mul_pow]
    split_ifs <;> ring
  calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ s0),
        (stopF p r 4 σ S + Pm p (CapExceeded (n := n) cap) * (4 * ((p * r : ℕ) : ℝ)) ^ S.card) :=
        sum_le_sum fun S _ => hW S
    _ = _ := sum_add_distrib
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => stopF_nonneg p r (by norm_num) σ S
        intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS ⊢
        omega
      · rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hPm
        exact sum_short_le (fun s => (4 * ((p * r : ℕ) : ℝ)) ^ s) (fun s => by positivity) s0

omit [NeZero (p * r)] in
/-- Case one at two primes. -/
theorem case1_two_le (hp : p.Prime) {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ)
    {α : ZMod p} (hα : α ≠ 0) (hT : 6 * T ≤ n) (hps : p ≤ s0) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
        (if S.card ≤ 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) then
          W2 (pairMat σ) r α (capOff cap) S else 0) ≤
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
        case1F p r 64 σ S := by
  have := Fact.mk hp
  refine sum_le_sum fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  unfold case1F
  split_ifs with hC
  · exact W2_case1_le (isDeg3_pairMat hσ) α hα (capOff cap) (fun x => capOff_nonneg cap x)
      (fun x => capOff_le_one cap x) (fun π x => capOff_perm cap π x) S (by omega) (by omega)
  · exact le_rfl

open Classical in
/-- **The pointwise near-dual bound for (6).** -/
theorem near6_pointwise (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp3 : 3 < p) (hr3 : 3 < r)
    {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ) {α : ZMod p} (hα : α ≠ 0)
    (hρ1 : ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ≤ 1) (hT : 16 * T ≤ n) (hn1 : 1 ≤ n)
    (hps : p ≤ s0) (hsT : s0 ≤ T) :
    ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod (p * r) => NearConst T y),
        fhat p (capOff cap)
            (α • ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ fun i => ((y i).cast : ZMod p))) *
          (if (pairMat σ).map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => ((y i).cast : ZMod r)) = 0
            then 1 else 0) - fhat p (capOff cap) (0 : Fin n → ZMod p)‖ ≤
      (p : ℝ) * (2 ^ n * ((p * r : ℕ) : ℝ) ^ T) *
          (((p : ℝ) + 1) ^ (n / (cap + 1)) *
            ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), stopF p r 4 σ S +
        Pm p (CapExceeded (n := n) cap) *
          ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r : ℕ) : ℝ)) ^ s +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
          case1F p r 64 σ S +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T ∧
            20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) < S.card),
          W2 (pairMat σ) r α (capOff cap) S := by
  have hA := isDeg3_pairMat hσ
  have hK : (0 : ℝ) ≤ ((p : ℝ) + 1) ^ (n / (cap + 1)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (2 * (n / (cap + 1) : ℕ) : ℝ) / p := by positivity
  have h1 := near_two_reduce hA hp hr hpr hp3 hr3 hα (capOff cap) hK hρ0 hρ1
    (fun v hv => norm_fhat_capOff_le cap hv) (T := T) (by omega)
  refine h1.trans ?_
  have hmode : (p : ℝ) * ((univ.filter fun z : Fin n → ZMod (p * r) =>
    (wsupp z).card ≤ T).card : ℝ) *
      (((p : ℝ) + 1) ^ (n / (cap + 1)) * ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) ≤
      (p : ℝ) * (2 ^ n * ((p * r : ℕ) : ℝ) ^ T) *
        (((p : ℝ) + 1) ^ (n / (cap + 1)) * ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) := by
    gcongr
    exact card_wsupp_le (p * r) T
  have hsplit := sum_supports_split (fun S => W2 (pairMat σ) r α (capOff cap) S)
    (fun S => W2_nonneg _ _ _ _ S) T s0
    (fun S => S.card ≤ 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card))
    (fun S => 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) < S.card)
    (fun S => not_le)
  have hshort := short_two_le (cap := cap) (r := r) hp hσ hα hsT
  have hc1 := case1_two_le (cap := cap) (r := r) hp hσ hα (T := T) (by omega) hps
  linarith

end six

/-! ### Estimate (5): the pointwise near-dual bound at one prime -/

section five

variable {p cap T s0 : ℕ} [NeZero p]

theorem short_one_le {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ) (r' : ℕ) (hr' : 1 ≤ r') :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ s0),
        W1 (pairMat σ) (capOn (p := p) cap) S ≤
      Pm p (CapExceeded (n := n) cap) *
        ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r' : ℕ) : ℝ)) ^ s := by
  have hA := isDeg3_pairMat hσ
  have hPm := Pm_nonneg (ℓ := p) (CapExceeded (n := n) cap)
  have hW : ∀ S : Finset (Fin n), W1 (pairMat σ) (capOn (p := p) cap) S ≤
      Pm p (CapExceeded (n := n) cap) * (4 * ((p * r' : ℕ) : ℝ)) ^ S.card := by
    intro S
    have h := W1_le hA (capOn cap) le_rfl hPm
      (fun v => by simpa using norm_fhat_capOn_le_prob (p := p) cap v) S
    refine h.trans ?_
    rw [zero_mul, zero_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hPm
    have : (p : ℝ) ≤ ((p * r' : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right p hr'
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  refine (sum_le_sum fun S _ => hW S).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hPm
  exact sum_short_le (fun s => (4 * ((p * r' : ℕ) : ℝ)) ^ s) (fun s => by positivity) s0

theorem case1_one_le (hp : p.Prime) {σ : Equiv.Perm (Fin n × Fin 3)} (hσ : IsPairing σ)
    (hT : 6 * T ≤ n) (hps : p ≤ s0) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
        (if S.card ≤ 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) then
          W1 (pairMat σ) (capOn (p := p) cap) S else 0) ≤
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
        case1F p 1 16 σ S := by
  have := Fact.mk hp
  refine sum_le_sum fun S hS => ?_
  simp only [mem_filter, mem_univ, true_and] at hS
  unfold case1F
  split_ifs with hC
  · have h := W1_case1_le (isDeg3_pairMat hσ) (capOn (p := p) cap) (fun x => capOn_nonneg cap x)
      (fun x => capOn_le_one cap x) (fun π x => capOn_perm cap π x) S (by omega) (by omega)
    refine h.trans (le_of_eq ?_)
    rw [kerOn_one, mul_one]
  · exact le_rfl

open Classical in
/-- **The pointwise near-dual bound for (5).** -/
theorem near5_pointwise (hp : p.Prime) (hp3 : 3 < p) {σ : Equiv.Perm (Fin n × Fin 3)}
    (hσ : IsPairing σ) (hρ1 : ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ≤ 1) (hT : 16 * T ≤ n)
    (hn1 : 1 ≤ n) (hps : p ≤ s0) (r' : ℕ) (hr' : 1 ≤ r') :
    ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod p => NearConst T y),
        fhat p (capOn cap) ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ y) -
          fhat p (capOn cap) (0 : Fin n → ZMod p)‖ ≤
      (p : ℝ) * (2 ^ n * (p : ℝ) ^ T) *
          (((p : ℝ) + 1) ^ (n / (cap + 1)) *
            ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) +
        Pm p (CapExceeded (n := n) cap) *
          ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r' : ℕ) : ℝ)) ^ s +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
          case1F p 1 16 σ S +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T ∧
            20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) < S.card),
          W1 (pairMat σ) (capOn (p := p) cap) S := by
  have hA := isDeg3_pairMat hσ
  have hK : (0 : ℝ) ≤ ((p : ℝ) + 1) ^ (n / (cap + 1)) := by positivity
  have hρ0 : (0 : ℝ) ≤ (2 * (n / (cap + 1) : ℕ) : ℝ) / p := by positivity
  have h1 := near_one_reduce hA hp hp3 (capOn cap) hK hρ0 hρ1
    (fun v _ => norm_fhat_capOn_le cap v) (T := T) (by omega)
  refine h1.trans ?_
  have hmode : (p : ℝ) * ((univ.filter fun z : Fin n → ZMod p => (wsupp z).card ≤ T).card : ℝ) *
      (((p : ℝ) + 1) ^ (n / (cap + 1)) * ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) ≤
      (p : ℝ) * (2 ^ n * (p : ℝ) ^ T) *
        (((p : ℝ) + 1) ^ (n / (cap + 1)) * ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) := by
    gcongr
    exact card_wsupp_le p T
  have hsplit := sum_supports_split (fun S => W1 (pairMat σ) (capOn (p := p) cap) S)
    (fun S => W1_nonneg _ _ S) T s0
    (fun S => S.card ≤ 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card))
    (fun S => 20 * ((zSet (pairMat σ) S).card + (hSet (pairMat σ) S).card) < S.card)
    (fun S => not_le)
  have hshort := short_one_le (p := p) (cap := cap) (s0 := s0) hσ r' hr'
  have hc1 := case1_one_le (cap := cap) hp hσ (T := T) (by omega) hps
  linarith

end five

/-! ### The level-`n` bounds -/

theorem pairExp_const' {d : ℕ} (hcard : 0 < (pairings n d).card) (c : ℝ) :
    pairExp n d (fun _ => c) = c := by
  unfold pairExp
  rw [sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < (pairings n d).card := by exact_mod_cast hcard
  rw [mul_div_cancel_left₀ _ this.ne']

theorem pairExp_five {d : ℕ} (hcard : 0 < (pairings n d).card) (a b : ℝ)
    (f g h : Equiv.Perm (Fin n × Fin d) → ℝ) :
    pairExp n d (fun σ => a + f σ + b + g σ + h σ) =
      a + pairExp n d f + b + pairExp n d g + pairExp n d h := by
  have e1 : (fun σ => a + f σ + b + g σ + h σ) =
      fun σ => (fun σ => (fun σ => (fun σ => (fun _ => a) σ + f σ) σ + (fun _ => b) σ) σ + g σ) σ +
        h σ := rfl
  rw [e1, pairExp_add, pairExp_add, pairExp_add, pairExp_add, pairExp_const' hcard,
    pairExp_const' hcard]

theorem pairExp_four {d : ℕ} (hcard : 0 < (pairings n d).card) (a b : ℝ)
    (g h : Equiv.Perm (Fin n × Fin d) → ℝ) :
    pairExp n d (fun σ => a + b + g σ + h σ) = a + b + pairExp n d g + pairExp n d h := by
  have e1 : (fun σ => a + b + g σ + h σ) =
      fun σ => (fun σ => (fun σ => (fun _ => a + b) σ) σ + g σ) σ + h σ := rfl
  rw [e1, pairExp_add, pairExp_add, pairExp_const' hcard]

section level

variable {p r cap T s0 : ℕ} [NeZero p] [NeZero r] [NeZero (p * r)]

open Classical in
/-- **Estimate (6) at a fixed level `n`.** -/
theorem six_level (hn : Even (n * 3)) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp3 : 3 < p)
    (hr3 : 3 < r) (hρ1 : ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ≤ 1) (hT : 16 * T ≤ n)
    (hn1 : 1 ≤ n) (hps : p ≤ s0) (hsT : s0 ≤ T) {ε2 : ℝ}
    (h2 : ∀ A : Matrix (Fin n) (Fin n) ℤ, IsDeg3 A → ∀ (α : ZMod p) (f : (Fin n → ZMod p) → ℝ),
      α ≠ 0 → (∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ ((p : ℝ) + 1) ^ (n / (cap + 1)) *
        ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (wsupp v).card) →
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T ∧
          20 * ((zSet A S).card + (hSet A S).card) < S.card), W2 A r α f S ≤ ε2) :
    ‖fourierForm n 3 (p * r) (gateFun p r T cap) (NearConst T) (fun _ => 1) - 1‖ ≤
      ((univ.filter fun y : Fin n → ZMod (p * r) => NearConst T y).card : ℝ) *
          (Pm p (NearConst (n := n) T) + Pm r (NearConst (n := n) T)) +
        Pm p (CapExceeded (n := n) cap) +
        ((p : ℝ) * (2 ^ n * ((p * r : ℕ) : ℝ) ^ T) *
          (((p : ℝ) + 1) ^ (n / (cap + 1)) *
            ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) +
        pairExp n 3 (fun σ => ∑ S ∈ univ.filter
          (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), stopF p r 4 σ S) +
        Pm p (CapExceeded (n := n) cap) *
          ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r : ℕ) : ℝ)) ^ s +
        pairExp n 3 (fun σ => ∑ S ∈ univ.filter
          (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T), case1F p r 64 σ S) +
        ε2) := by
  have hcard := pairings_card_pos (d := 3) hn
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  obtain ⟨α, β, hαu, hβu, hα⟩ := eM_split hcop
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Fact (1 < r) := ⟨hr.one_lt⟩
  have hα0 : α ≠ 0 := hαu.ne_zero
  have hβ0 : β ≠ 0 := hβu.ne_zero
  have hrel : ‖fourierForm n 3 (p * r) (gateFun p r T cap) (NearConst T) (fun _ => 1) -
      pairExpC n 3 (fun σ => ∑ y ∈ univ.filter (fun y : Fin n → ZMod (p * r) => NearConst T y),
        fhat p (capOff cap)
            (α • ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ fun i => ((y i).cast : ZMod p))) *
          (if (pairMat σ).map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => ((y i).cast : ZMod r)) = 0
            then 1 else 0))‖ ≤
      ((univ.filter fun y : Fin n → ZMod (p * r) => NearConst T y).card : ℝ) *
        (Pm p (NearConst (n := n) T) + Pm r (NearConst (n := n) T)) :=
    release_two hp hr hpr hβ0 hα T cap
  set X : Equiv.Perm (Fin n × Fin 3) → ℂ := fun σ =>
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod (p * r) => NearConst T y),
      fhat p (capOff cap)
          (α • ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ fun i => ((y i).cast : ZMod p))) *
        (if (pairMat σ).map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => ((y i).cast : ZMod r)) = 0
          then 1 else 0) with hX
  have hPm := Pm_nonneg (ℓ := p) (CapExceeded (n := n) cap)
  set c0 : ℂ := fhat p (capOff cap) (0 : Fin n → ZMod p) with hc0
  have hc0' : c0 = 1 - (Pm p (CapExceeded (n := n) cap) : ℂ) := fhat_capOff_zero cap
  have hE : ‖pairExpC n 3 X - c0‖ ≤ _ := norm_pairExpC_sub_const_le hcard X c0
  set mode : ℝ := (p : ℝ) * (2 ^ n * ((p * r : ℕ) : ℝ) ^ T) *
    (((p : ℝ) + 1) ^ (n / (cap + 1)) * ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T))
  set sh : ℝ := Pm p (CapExceeded (n := n) cap) *
    ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r : ℕ) : ℝ)) ^ s
  have hpt : pairExp n 3 (fun σ => ‖X σ - c0‖) ≤
      pairExp n 3 (fun σ => mode +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), stopF p r 4 σ S +
        sh +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
          case1F p r 64 σ S +
        ε2) := by
    refine pairExp_mono fun σ hσ => ?_
    have h6 := near6_pointwise (cap := cap) (T := T) hp hr hpr hp3 hr3 hσ hα0 hρ1 hT hn1 hps hsT
    have hc2 := h2 (pairMat σ) (isDeg3_pairMat hσ) α (capOff cap) hα0
      (fun v hv => norm_fhat_capOff_le cap hv)
    exact h6.trans (by linarith)
  rw [pairExp_five hcard, pairExp_const' hcard] at hpt
  have hlast : ‖pairExpC n 3 X - 1‖ ≤ ‖pairExpC n 3 X - c0‖ + Pm p (CapExceeded (n := n) cap) := by
    have : pairExpC n 3 X - 1 = (pairExpC n 3 X - c0) + (c0 - 1) := by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
    rw [hc0', show (1 : ℂ) - (Pm p (CapExceeded (n := n) cap) : ℂ) - 1 =
      -((Pm p (CapExceeded (n := n) cap) : ℝ) : ℂ) by ring, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hPm]
  have htri : ‖fourierForm n 3 (p * r) (gateFun p r T cap) (NearConst T) (fun _ => 1) - 1‖ ≤
      ‖fourierForm n 3 (p * r) (gateFun p r T cap) (NearConst T) (fun _ => 1) -
        pairExpC n 3 X‖ + ‖pairExpC n 3 X - 1‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub
      (fourierForm n 3 (p * r) (gateFun p r T cap) (NearConst T) (fun _ => 1)) (pairExpC n 3 X) 1
    exact this
  linarith

open Classical in
/-- **Estimate (5) at a fixed level `n`.** -/
theorem five_level {p : ℕ} [NeZero p] (hn : Even (n * 3)) (hp : p.Prime) (hp3 : 3 < p)
    (hρ1 : ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ≤ 1) (hT : 16 * T ≤ n) (hn1 : 1 ≤ n)
    (hps : p ≤ s0) (r' : ℕ) (hr' : 1 ≤ r') {ε1 : ℝ}
    (h1 : ∀ A : Matrix (Fin n) (Fin n) ℤ, IsDeg3 A → ∀ (f : (Fin n → ZMod p) → ℝ),
      (∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ ((p : ℝ) + 1) ^ (n / (cap + 1)) *
        ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (wsupp v).card) →
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T ∧
          20 * ((zSet A S).card + (hSet A S).card) < S.card), W1 A f S ≤ ε1) :
    pairExp n 3 (fun σ => (badKernelCount (pairMat σ) p T cap : ℝ)) ≤
      ‖twistForm n 3 p (fun x => if ¬ NearConst T x ∧ CapExceeded cap x then 1 else 0)
          (fun _ => 1) 0 -
        fourierForm n 3 p (fun x => if ¬ NearConst T x ∧ CapExceeded cap x then 1 else 0)
          (NearConst T) (fun _ => 1)‖ +
      ((univ.filter fun y : Fin n → ZMod p => NearConst T y).card : ℝ) *
          Pm p (NearConst (n := n) T) +
        Pm p (CapExceeded (n := n) cap) +
        ((p : ℝ) * (2 ^ n * (p : ℝ) ^ T) *
          (((p : ℝ) + 1) ^ (n / (cap + 1)) *
            ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T)) +
        Pm p (CapExceeded (n := n) cap) *
          ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r' : ℕ) : ℝ)) ^ s +
        pairExp n 3 (fun σ => ∑ S ∈ univ.filter
          (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T), case1F p 1 16 σ S) +
        ε1) := by
  have hcard := pairings_card_pos (d := 3) hn
  set g : (Fin n → ZMod p) → ℂ := fun x => if ¬ NearConst T x ∧ CapExceeded cap x then 1 else 0
  have hE0 : 0 ≤ pairExp n 3 (fun σ => (badKernelCount (pairMat σ) p T cap : ℝ)) :=
    pairExp_nonneg fun σ => Nat.cast_nonneg _
  have heq := pairExp_badKernel_eq (n := n) (p := p) T cap
  set Y : Equiv.Perm (Fin n × Fin 3) → ℂ := fun σ =>
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => NearConst T y),
      fhat p (capOn cap) ((pairMat σ).map (Int.cast : ℤ → ZMod p) *ᵥ y) with hY
  have hrel : ‖fourierForm n 3 p g (NearConst T) (fun _ => 1) - pairExpC n 3 Y‖ ≤
      ((univ.filter fun y : Fin n → ZMod p => NearConst T y).card : ℝ) *
        Pm p (NearConst (n := n) T) := release_one T cap
  have hPm := Pm_nonneg (ℓ := p) (CapExceeded (n := n) cap)
  set c1 : ℂ := fhat p (capOn cap) (0 : Fin n → ZMod p) with hc1
  have hc1' : c1 = (Pm p (CapExceeded (n := n) cap) : ℂ) := fhat_capOn_zero cap
  have hE : ‖pairExpC n 3 Y - c1‖ ≤ _ := norm_pairExpC_sub_const_le hcard Y c1
  set mode : ℝ := (p : ℝ) * (2 ^ n * (p : ℝ) ^ T) *
    (((p : ℝ) + 1) ^ (n / (cap + 1)) * ((2 * (n / (cap + 1) : ℕ) : ℝ) / p) ^ (n - 3 * T))
  set sh : ℝ := Pm p (CapExceeded (n := n) cap) *
    ∑ s ∈ range (s0 + 1), (n.choose s : ℝ) * (4 * ((p * r' : ℕ) : ℝ)) ^ s
  have hpt : pairExp n 3 (fun σ => ‖Y σ - c1‖) ≤
      pairExp n 3 (fun σ => mode + sh +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => s0 < S.card ∧ S.card ≤ T),
          case1F p 1 16 σ S + ε1) := by
    refine pairExp_mono fun σ hσ => ?_
    have h5 := near5_pointwise (cap := cap) (T := T) (s0 := s0) hp hp3 hσ hρ1 hT hn1 hps r' hr'
    have hc2 := h1 (pairMat σ) (isDeg3_pairMat hσ) (capOn (p := p) cap)
      (fun v _ => norm_fhat_capOn_le cap v)
    exact h5.trans (by linarith)
  rw [pairExp_four hcard, pairExp_const' hcard] at hpt
  have hc1n : ‖c1‖ = Pm p (CapExceeded (n := n) cap) := by
    rw [hc1', Complex.norm_real, Real.norm_of_nonneg hPm]
  have htw : twistForm n 3 p g (fun _ => 1) 0 =
      (twistForm n 3 p g (fun _ => 1) 0 - fourierForm n 3 p g (NearConst T) (fun _ => 1)) +
        (fourierForm n 3 p g (NearConst T) (fun _ => 1) - pairExpC n 3 Y) +
        (pairExpC n 3 Y - c1) + c1 := by ring
  have hnorm : pairExp n 3 (fun σ => (badKernelCount (pairMat σ) p T cap : ℝ)) =
      ‖twistForm n 3 p g (fun _ => 1) 0‖ := by
    rw [← heq, Complex.norm_real, Real.norm_of_nonneg hE0]
  rw [hnorm]
  have n4 : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    have h1 := norm_add_le (a + b + c) d
    have h2 := norm_add_le (a + b) c
    have h3 := norm_add_le a b
    linarith
  have h4 := n4 (twistForm n 3 p g (fun _ => 1) 0 - fourierForm n 3 p g (NearConst T) (fun _ => 1))
    (fourierForm n 3 p g (NearConst T) (fun _ => 1) - pairExpC n 3 Y) (pairExpC n 3 Y - c1) c1
  rw [← htw] at h4
  linarith

end level

/-! ### Eventual parameter facts for `d = 3` -/

theorem tendsto_of_pow_zero {l : Filter ℕ} {f : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ 0 * f n) l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  h.congr fun n => by rw [pow_zero, one_mul]

theorem eventually_pThree_le_sZero : ∀ᶠ n : ℕ in atTop, pThree n ≤ sZero n := by
  filter_upwards [eventually_rpow_gt (y := 1 / 2) (by norm_num) 40, eventually_ge_atTop 1]
    with n h40 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hsplit : (n : ℝ) ^ (99 / 100 : ℝ) =
      (n : ℝ) ^ (49 / 100 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  have hp := pThree_le n
  unfold sZero
  apply Nat.le_floor
  rw [hsplit, le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
  nlinarith [mul_le_mul_of_nonneg_left h40.le (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ))]

theorem eventually_sZero_le_floor {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, sZero n ≤ ⌊δ * n⌋₊ := by
  filter_upwards [eventually_rpow_gt (y := 1 / 100) (by norm_num) (1 / (10 * δ)),
    eventually_ge_atTop 1] with n hx hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : (n : ℝ) = (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  rw [div_lt_iff₀ (by positivity)] at hx
  have h0 : 0 ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by positivity
  unfold sZero
  apply Nat.floor_mono
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10)]
  calc (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) * ((n : ℝ) ^ (1 / 100 : ℝ) * (10 * δ)) :=
        le_mul_of_one_le_right h0 hx.le
    _ = δ * ((n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) * 10 := by ring
    _ = δ * n * 10 := by rw [← hsplit]

theorem eventually_rho_le_one : ∀ᶠ n : ℕ in atTop,
    (2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n ≤ 1 := by
  filter_upwards [eventually_rho_le, eventually_ge_atTop 1] with n h hn
  exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num))

theorem sixteen_floor_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 16) (n : ℕ) :
    16 * ⌊δ * n⌋₊ ≤ n := by
  have := floor_le_div (n := n) hδ0 hδ
  have h : ((16 * ⌊δ * n⌋₊ : ℕ) : ℝ) ≤ n := by push_cast; linarith
  exact_mod_cast h

theorem hpr_two {B : ℝ} (hB : 1 ≤ B) : ∀ᶠ n in evenAtTop 3, (pThree n).Prime ∧ 3 < pThree n ∧
    (rThree B n = 1 ∨ ((rThree B n).Prime ∧ 3 < rThree B n ∧ rThree B n ≠ pThree n)) ∧
    ((pThree n * rThree B n : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n := by
  refine evenAtTop_le_atTop 3 ?_
  filter_upwards [eventually_three_lt_rThree_lt_pThree hB, eventually_ge_atTop 1] with n h hn
  exact ⟨pThree_prime n, by omega, Or.inr ⟨rThree_prime B n, h.1, by omega⟩,
    pThree_mul_rThree_le hB hn⟩

theorem hpr_one {B : ℝ} (hB : 1 ≤ B) : ∀ᶠ n in evenAtTop 3, (pThree n).Prime ∧ 3 < pThree n ∧
    ((fun _ : ℕ => 1) n = 1 ∨ (((fun _ : ℕ => 1) n).Prime ∧ 3 < (fun _ : ℕ => 1) n ∧
      (fun _ : ℕ => 1) n ≠ pThree n)) ∧
    ((pThree n * (fun _ : ℕ => 1) n : ℕ) : ℝ) ≤ 20 * B * Real.sqrt n := by
  refine evenAtTop_le_atTop 3 ?_
  filter_upwards [eventually_three_lt_rThree_lt_pThree hB, eventually_ge_atTop 1] with n h hn
  refine ⟨pThree_prime n, by omega, Or.inl rfl, ?_⟩
  refine le_trans ?_ (pThree_mul_rThree_le hB hn)
  exact_mod_cast Nat.mul_le_mul_left _ (rThree_prime B n).one_lt.le

/-! ### Estimate (6) for `d = 3` -/

open Classical in
theorem near6_three {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 400)
    (hstop : Tendsto (fun n : ℕ => pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          stopF (pThree n) (rThree B n) 4 σ S)) (evenAtTop 3) (𝓝 0))
    (hc1 : Tendsto (fun n : ℕ => pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          case1F (pThree n) (rThree B n) 64 σ S)) (evenAtTop 3) (𝓝 0))
    {ε2 : ℕ → ℝ} (hε2 : Tendsto ε2 atTop (𝓝 0))
    (hW2 : ∀ᶠ n in atTop, ∀ [NeZero (pThree n)] [NeZero (rThree B n)],
        ∀ A : Matrix (Fin n) (Fin n) ℤ, IsDeg3 A →
        ∀ (α : ZMod (pThree n)) (f : (Fin n → ZMod (pThree n)) → ℝ), α ≠ 0 →
        (∀ v, v ≠ 0 → ‖fhat (pThree n) f v‖ ≤ KfThree n * rhoThree n ^ (wsupp v).card) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
            20 * ((zSet A S).card + (hSet A S).card) < S.card),
          W2 A (rThree B n) α f S ≤ ε2 n) :
    ∀ ε > 0, ∀ᶠ n in evenAtTop 3, ∀ [NeZero (pThree n * rThree B n)],
      ‖fourierForm n 3 (pThree n * rThree B n)
          (gateFun (pThree n) (rThree B n) ⌊δ * n⌋₊ (capThree n))
          (NearConst ⌊δ * n⌋₊) (fun _ => 1) - 1‖ ≤ ε := by
  intro ε hε
  have l := evenAtTop_le_atTop 3
  have hU : Tendsto (fun n : ℕ =>
      (((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n *
          ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊) *
        (Pm (n := n) (pThree n) (NearConst ⌊δ * n⌋₊) +
          Pm (n := n) (rThree B n) (NearConst ⌊δ * n⌋₊)) +
      Pm (n := n) (pThree n) (CapExceeded (capThree n)) +
      (pThree n : ℝ) * (2 ^ n * ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊) *
        (((pThree n : ℝ) + 1) ^ (n / (capThree n + 1)) *
          ((2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n) ^ (n - 3 * ⌊δ * n⌋₊)) +
      pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          stopF (pThree n) (rThree B n) 4 σ S) +
      (∑ s ∈ range (sZero n + 1),
          (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s) *
        Pm (n := n) (pThree n) (CapExceeded (capThree n)) +
      pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          case1F (pThree n) (rThree B n) 64 σ S) +
      ε2 n) (evenAtTop 3) (𝓝 0) := by
    have t1 := (tendsto_of_pow_zero (tendsto_release_two hB hδ0 hδ 0)).mono_left l
    have t2 := tendsto_Pm_cap_zero.mono_left l
    have t3 := (tendsto_of_pow_zero (tendsto_mode_two hB hδ0 (by linarith) 0)).mono_left l
    have t5 := (tendsto_of_pow_zero (tendsto_short_cap hB 0)).mono_left l
    have t7 := hε2.mono_left l
    have h := (((((t1.add t2).add t3).add hstop).add t5).add hc1).add t7
    simp only [add_zero] at h
    exact h
  filter_upwards [hU (Iic_mem_nhds hε), eventually_even 3, l (eventually_ge_atTop 1),
    l (eventually_three_lt_rThree_lt_pThree hB), l eventually_rho_le_one,
    l eventually_pThree_le_sZero, l (eventually_sZero_le_floor hδ0), l hW2]
    with n hUn hn hn1 hpr hρ hps hsT hW _
  have hUn' := Set.mem_Iic.mp hUn
  have hb := six_level (p := pThree n) (r := rThree B n) (cap := capThree n) (T := ⌊δ * n⌋₊)
    (s0 := sZero n) hn (pThree_prime n) (rThree_prime B n) (by omega) (by omega) hpr.1 hρ
    (sixteen_floor_le hδ0.le (by linarith) n) hn1 hps hsT (ε2 := ε2 n)
    (fun A hA α f hα hf => hW A hA α f hα (fun v hv => by
      unfold KfThree rhoThree; push_cast; exact hf v hv))
  have hc0 := card_nearConst_le (n := n) (pThree n * rThree B n) ⌊δ * n⌋₊
  have hc : ((univ.filter fun y : Fin n → ZMod (pThree n * rThree B n) =>
        NearConst ⌊δ * n⌋₊ y).card : ℝ) ≤
      ((pThree n * rThree B n : ℕ) : ℝ) * 2 ^ n * ((pThree n * rThree B n : ℕ) : ℝ) ^ ⌊δ * n⌋₊ := by
    calc _ ≤ (((pThree n * rThree B n) * (2 ^ n * (pThree n * rThree B n) ^ ⌊δ * n⌋₊) : ℕ) : ℝ)
      := by
          exact_mod_cast hc0
      _ = _ := by push_cast; ring
  have hP := add_nonneg (Pm_nonneg (ℓ := pThree n) (NearConst (n := n) ⌊δ * n⌋₊))
    (Pm_nonneg (ℓ := rThree B n) (NearConst (n := n) ⌊δ * n⌋₊))
  have hm := mul_le_mul_of_nonneg_right hc hP
  have hcomm : Pm (n := n) (pThree n) (CapExceeded (capThree n)) *
      ∑ s ∈ range (sZero n + 1),
        (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s =
      (∑ s ∈ range (sZero n + 1),
        (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s) *
      Pm (n := n) (pThree n) (CapExceeded (capThree n)) := mul_comm _ _
  linarith

/-! ### Estimate (5') for `d = 3` -/

open Classical in
theorem near5_three {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 400)
    (hc1 : ∀ K : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ K * pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          case1F (pThree n) 1 16 σ S)) (evenAtTop 3) (𝓝 0))
    (hW1 : ∀ Kexp : ℕ, ∃ ε : ℕ → ℝ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ Kexp * ε n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ [NeZero (pThree n)],
        ∀ A : Matrix (Fin n) (Fin n) ℤ, IsDeg3 A →
        ∀ (f : (Fin n → ZMod (pThree n)) → ℝ),
        (∀ v, v ≠ 0 → ‖fhat (pThree n) f v‖ ≤ KfThree n * rhoThree n ^ (wsupp v).card) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊ ∧
            20 * ((zSet A S).card + (hSet A S).card) < S.card),
          W1 A f S ≤ ε n) (K : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ K *
        pairExp n 3 (fun σ => (badKernelCount (pairMat σ) (pThree n) ⌊δ * n⌋₊ (capThree n) : ℝ)))
      (evenAtTop 3) (𝓝 0) := by
  obtain ⟨ε1, hε1, hW⟩ := hW1 K
  obtain ⟨c, hc, C, hfar⟩ := fourier5_far_three hδ0 (by linarith : δ ≤ 1)
  have l := evenAtTop_le_atTop 3
  have t0 := (tendsto_pow_mul_exp_neg hc C K).mono_left l
  have t1 := (tendsto_release_one hδ0 hδ K).mono_left l
  have t2 := (tendsto_Pm_cap K).mono_left l
  have t3 := (tendsto_mode_one hδ0 (by linarith) K).mono_left l
  have t4 := (tendsto_short_cap hB K).mono_left l
  have t6 := hε1.mono_left l
  have hU := (((((t0.add t1).add t2).add t3).add t4).add (hc1 K)).add t6
  simp only [add_zero] at hU
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (pairExp_nonneg fun σ => Nat.cast_nonneg _)) ?_ hU
  filter_upwards [hfar, eventually_even 3, l (eventually_ge_atTop 1),
    l (eventually_three_lt_rThree_lt_pThree hB), l eventually_rho_le_one,
    l eventually_pThree_le_sZero, l hW] with n hF hn hn1 hpr hρ hps hWn
  have hb := five_level (p := pThree n) (cap := capThree n) (T := ⌊δ * n⌋₊)
    (s0 := sZero n) hn (pThree_prime n) (by omega) hρ
    (sixteen_floor_le hδ0.le (by linarith) n) hn1 hps (rThree B n) (rThree_prime B n).one_lt.le
    (ε1 := ε1 n)
    (fun A hA f hf => hWn A hA f (fun v hv => by
      unfold KfThree rhoThree; push_cast; exact hf v hv))
  have hg := hF (fun x => if ¬ NearConst ⌊δ * n⌋₊ x ∧ CapExceeded (capThree n) x then 1 else 0)
    (fun x => by split_ifs <;> simp) (fun x hx => by simp [hx])
  have hc0 := card_nearConst_le (n := n) (pThree n) ⌊δ * n⌋₊
  have hc : ((univ.filter fun y : Fin n → ZMod (pThree n) =>
        NearConst ⌊δ * n⌋₊ y).card : ℝ) ≤
      (pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊ := by
    calc _ ≤ (((pThree n) * (2 ^ n * (pThree n) ^ ⌊δ * n⌋₊) : ℕ) : ℝ) := by
          exact_mod_cast hc0
      _ = _ := by push_cast; ring
  have hm := mul_le_mul_of_nonneg_right hc
    (Pm_nonneg (ℓ := pThree n) (NearConst (n := n) ⌊δ * n⌋₊))
  have key := hb.trans (by linarith : _ ≤ C * Real.exp (-(c * n)) +
      (pThree n : ℝ) * 2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊ *
        Pm (n := n) (pThree n) (NearConst ⌊δ * n⌋₊) +
      Pm (n := n) (pThree n) (CapExceeded (capThree n)) +
      (pThree n : ℝ) * (2 ^ n * (pThree n : ℝ) ^ ⌊δ * n⌋₊) *
        (((pThree n : ℝ) + 1) ^ (n / (capThree n + 1)) *
          ((2 * ((n / (capThree n + 1) : ℕ) : ℝ)) / pThree n) ^ (n - 3 * ⌊δ * n⌋₊)) +
      (∑ s ∈ range (sZero n + 1),
          (n.choose s : ℝ) * (4 * ((pThree n * rThree B n : ℕ) : ℝ)) ^ s) *
        Pm (n := n) (pThree n) (CapExceeded (capThree n)) +
      pairExp n 3 (fun σ => ∑ S ∈ univ.filter
        (fun S : Finset (Fin n) => sZero n < S.card ∧ S.card ≤ ⌊δ * n⌋₊),
          case1F (pThree n) 1 16 σ S) +
      ε1 n)
  have hK := mul_le_mul_of_nonneg_left key (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) K)
  refine hK.trans (le_of_eq ?_)
  unfold sZero
  ring

/-! ### Proposition 1.4 for `d = 3`, and Theorem 1.1 for `d = 3` -/

theorem fourierEstimatesB_three : ∀ δ₀ : ℝ, 0 < δ₀ → FourierEstimatesB 3 δ₀ := by
  intro δ₀ hδ₀ B hB
  obtain ⟨δs, hδs, hstop⟩ := stopping_kernel_sum (p := pThree) (r := rThree B) hB (hpr_two hB)
    (C1 := 4) (by norm_num)
  obtain ⟨δa, hδa, hcase2p⟩ := case_one_sum (p := pThree) (r := rThree B) hB (hpr_two hB)
    (C1 := 64) (by norm_num)
  obtain ⟨δb, hδb, hcase1p⟩ := case_one_sum (p := pThree) (r := fun _ => 1) hB (hpr_one hB)
    (C1 := 16) (by norm_num)
  obtain ⟨δc, hδc, hW2⟩ := case2_sum_W2 hB
  obtain ⟨δd, hδd, hW1⟩ := case2_sum_W1
  obtain ⟨δ, hδ0, hδ₀le, hδsle, hδale, hδble, hδcle, hδdle, hδ400⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ δs ∧ δ ≤ δa ∧ δ ≤ δb ∧ δ ≤ δc ∧ δ ≤ δd ∧ δ ≤ 1 / 400 :=
    ⟨min δ₀ (min (min δs δa) (min (min δb δc) (min δd (1 / 400)))),
      lt_min hδ₀ (lt_min (lt_min hδs hδa) (lt_min (lt_min hδb hδc) (lt_min hδd (by norm_num)))),
      by simp [min_le_iff]⟩
  obtain ⟨ε2, hε2, hW2δ⟩ := hW2 δ hδ0 hδcle 0
  refine ⟨δ, hδ0, hδ₀le, pThree, rThree B, capThree, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the primes
    refine evenAtTop_le_atTop 3 ?_
    filter_upwards [eventually_three_lt_rThree_lt_pThree hB, eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (20 * B)] with n h hn hnB
    refine ⟨pThree_prime n, rThree_prime B n, by omega, by omega, h.1, ?_, ?_⟩
    · have hlt := lt_pThree_mul_rThree B n
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      have h0 : 0 ≤ B * Real.sqrt n := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have := mul_self_le_mul_self h0 hlt.le
      have e : B * Real.sqrt n * (B * Real.sqrt n) = B ^ 2 * n := by
        rw [show B * Real.sqrt n * (B * Real.sqrt n) = B ^ 2 * Real.sqrt n ^ 2 by ring, hs]
      rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one, sq (((pThree n * rThree B n : ℕ) : ℝ))]
      linarith
    · have hsq : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn))
      refine (pThree_mul_rThree_le hB hn).trans ?_
      have : 20 * B * Real.sqrt n ≤ (n : ℝ) * n :=
        mul_le_mul hnB hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      nlinarith
  · exact fun _ _ => ⟨zero_le_one, le_rfl⟩
  · intro K
    simp only [sub_self]
    have : ∀ n : ℕ, pairExp n 3 (fun _ => (0 : ℝ)) = 0 := fun n => by
      unfold pairExp; simp
    simp only [this, mul_zero]
    exact tendsto_const_nhds
  · exact near5_three hB hδ0 hδ400 (hcase1p δ hδ0 hδble) (fun K => hW1 δ hδ0 hδdle K)
  · exact near6_three hB hδ0 hδ400 (hstop δ hδ0 hδsle) (by simpa using hcase2p δ hδ0 hδale 0)
      (tendsto_of_pow_zero hε2) hW2δ
  · exact fourier7_three hB hδ0 (by linarith)

/-- **Theorem 1.1 for `d = 3`**, unconditionally. -/
theorem singularityAsymptotic_three : SingularityAsymptotic 3 :=
  singularityAsymptotic_of_fourierB 3 (by norm_num) fourierEstimatesB_three

/-- **Theorem 1.1 for `d = 3`, explicit form**: `n · P(det A_{n,3} = 0) → 8/9`. -/
theorem singular_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 IsSingular) (evenAtTop 3) (𝓝 (8 / 9)) := by
  have h := singularityAsymptotic_three
  unfold SingularityAsymptotic at h
  rw [twinConst_three] at h
  simpa using h

end SharpSingularity
