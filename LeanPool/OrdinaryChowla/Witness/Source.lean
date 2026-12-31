/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Small
public import LeanPool.OrdinaryChowla.Witness.Stages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Full-interval witnesses with a fixed source of local tests

Both detection orders are selected before the stage. The resulting
complexity bound is uniform in the number of completed stages.
-/

@[expose] public section
noncomputable section

/-! ## Exponential calibration of the dyadic witness -/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

theorem exp_neg_le_dyadic {u : ℕ} {x : ℝ} (h : (u : ℝ) ≤ x) :
    exp (-x) ≤ (2⁻¹ : ℝ) ^ u := by
  rw [← Real.log_le_log_iff
    (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_inv, mul_neg,
    neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg u)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)] :
      Real.log 2 ≤ 1)).trans h

theorem dyadic_le_exp_neg {u : ℕ} {x : ℝ} (h : 2 * x ≤ (u : ℝ)) :
    (2⁻¹ : ℝ) ^ u ≤ exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hl : Real.log (2⁻¹ : ℝ) ≤ -(1 / 2 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg u)]

theorem dyadic_le_length {u H : ℕ} {x : ℝ} (hu : (u : ℝ) ≤ x)
    (hh : exp x ≤ H) : 2 ^ u ≤ H := by
  have h : (2 : ℝ) ^ u ≤ H := by
    have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ u ≤ (exp 1) ^ u := pow_le_pow_left₀ (by norm_num) he _
      _ = exp u := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ exp x := Real.exp_le_exp.mpr hu
      _ ≤ H := hh
  exact_mod_cast h

/-- Express the local precision as an integer number of binary digits. -/
theorem binary_precision (s : ℕ) {c : ℕ} (hc : 2 ≤ c) {p : ℝ} (hp : 0 ≤ p) :
    ∃ u : ℕ, (2⁻¹ : ℝ) ^ u ≤ exp (-((p + c) ^ c)) ^ (2 ^ s) * exp (-p) ∧
      (u : ℝ) + 1 ≤ (2 * (2 : ℝ) ^ s + 4) * (p + c) ^ c := by
  let x := (p + c) ^ c
  let n := (2 : ℝ) ^ s
  let u := ⌈2 * (n * x + p)⌉₊
  have h₀ : (1 : ℝ) ≤ p + c := by
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have h₁ : p + c ≤ x := by
    simpa only [pow_one] using pow_le_pow_right₀ h₀ (show 1 ≤ c by omega)
  have hx : 1 ≤ x := h₀.trans h₁
  have hn : 0 < n := by unfold n; positivity
  refine ⟨u, ?_, ?_⟩
  · rw [← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_pow, Nat.cast_ofNat, mul_neg,
      ← neg_add]
    exact dyadic_le_exp_neg (Nat.le_ceil _)
  · have hu : (u : ℝ) < 2 * (n * x + p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpc : p ≤ x := (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans h₁
    change (u : ℝ) + 1 ≤ (2 * n + 4) * x
    linarith

/-- One polynomial in the input precision controls the column lengths,
    the sieve cutoff and the final inverse correlation. -/
theorem precision_bound (s A : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ u : ℕ,
      (2⁻¹ : ℝ) ^ u ≤ exp (-((p + c) ^ c)) ^ (2 ^ s) * exp (-p) ∧
      ((A * (u + 1) ^ 2 : ℕ) : ℝ) ≤ (p + C) ^ C := by
  let K : ℕ := A * (2 * 2 ^ s + 4) ^ 2
  let C : ℕ := K + c * 2 + 1
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C, hC, ?_⟩
  intro p hp
  obtain ⟨u, hu, hub⟩ := binary_precision s hc hp
  refine ⟨u, hu, ?_⟩
  have hk : (K : ℝ) ≤ p + C := by
    have h : (K : ℝ) ≤ C := by exact_mod_cast (show K ≤ C by unfold C; omega)
    exact h.trans (le_add_of_nonneg_left hp)
  have hcc : (c : ℝ) ≤ C := by exact_mod_cast (show c ≤ C by unfold C; omega)
  have h₁ : (1 : ℝ) ≤ p + C := by
    have : (2 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  calc
    _ = (A : ℝ) * ((u : ℝ) + 1) ^ 2 := by push_cast; rfl
    _ ≤ (A : ℝ) * ((2 * (2 : ℝ) ^ s + 4) * (p + c) ^ c) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hub _) (Nat.cast_nonneg _)
    _ = (K : ℝ) * (p + c) ^ (c * 2) := by unfold K; push_cast; rw [pow_mul]; ring
    _ ≤ (p + C) * (p + C) ^ (c * 2) :=
      mul_le_mul hk (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hcc) _)
        (by positivity) (by positivity)
    _ = (p + C) ^ (c * 2 + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold C; omega)

end Chowla.Witness

end

/-! ## Quantitative Gowers detection at all prime-row stages

Only the local direct implication at the chosen precision is required.
The global Gowers order is 2^s − 1 at positive stages, and 2^(2^s) − 1
at stage zero. Both the scale requirement and the inverse detection
threshold are bounded by one exponential of a fixed polynomial.
-/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s c : ℕ}

/-- Quantitative full-interval detection in exponential parameters. -/
theorem high_family (hs : 0 < s) (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {P H H₀ j : ℕ} {W : IntegerWaves} {D η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      0 ≤ p → H = H₀ * P ^ j → exp ((p + C) ^ C) ≤ H₀ → H₀ ^ 2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) →
      (∀ M, 0 < M → Extract.Direct W s M (exp (-p)) (exp (-((p + c) ^ c)))) →
      4 * D * exp (-p) ≤ η ^ 2 / 4 →
      High W S (P * H) w (stageOrder s j) η (exp (-((p + C) ^ C))) := by
  obtain ⟨A, _, hstage⟩ := high_stages hs
  obtain ⟨C, hC, hb⟩ := precision_bound s A hc
  refine ⟨C, hC, ?_⟩
  intro p P H H₀ j W D η S w hp hh hh₀ hP hS hD hw hcap hd he
  obtain ⟨u, hu, hb'⟩ := hb p hp
  have h₀ := dyadic_le_length hb' hh₀
  have hb₁ : A * (u + 1) ≤ A * (u + 1) ^ 2 := Nat.mul_le_mul_left _ (by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact weaker (hstage hh h₀ hP hS hD hw hcap (exp_pos _).le (exp_pos _) hu hd he)
    (exp_neg_le_dyadic ((Nat.cast_le.mpr hb₁).trans hb'))

end Chowla.Witness

end

/-! ## Scale bookkeeping for the direct and inverse estimates -/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {a b c : ℕ}

/-- The precision 5z + c compensates for density exp(2z) and the
    squared signal required by minimax. -/
theorem exp_pairing_budget (c : ℕ) {z : ℝ} (hz : 100 ≤ z) :
    4 * exp (2 * z) * exp (-(5 * z + c)) ≤ exp (-z) ^ 2 / 4 := by
  have h₁ : (16 : ℝ) ≤ exp z := by linarith [add_one_le_exp z]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    _ = 16 * exp (2 * z) * exp (-(5 * z + c)) := by ring
    _ ≤ exp z * exp (2 * z) * exp (-(5 * z + c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) c]

/-- A common exponent absorbs every inverse estimate up to order-bound b. -/
theorem source_scale (c b : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {z : ℝ} {d : ℕ}, 100 ≤ z → 2 ≤ d → d ≤ b →
      let t := (5 * z + c + a) ^ a
      let q := (t + 1 + d) ^ d
      2 ≤ t ∧ t ≤ (z + C) ^ C ∧ 2 ≤ q ∧ q ≤ (z + C) ^ C := by
  let C := c + a + b + (2 * a + 1) * b + 10
  refine ⟨C, by unfold C; omega, ?_⟩
  intro z d hz hd hdb t q
  have hca : (c : ℝ) + a ≤ C := by exact_mod_cast (show c + a ≤ C by unfold C; omega)
  have hdc : (d : ℝ) ≤ C := by exact_mod_cast (show d ≤ C by unfold C; omega)
  have hx : (6 : ℝ) ≤ z + C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx' : (1 : ℝ) ≤ z + C := by linarith
  have ht : 2 ≤ t := by
    have h : (2 : ℝ) ≤ 5 * z + c + a := by
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) a]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have ht' : t ≤ (z + C) ^ (2 * a) := by
    rw [pow_mul]
    have h : 5 * z + c + a ≤ (z + C) ^ 2 := calc
      _ ≤ 6 * (z + C) := by linarith [Nat.cast_nonneg (α := ℝ) C]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)
    have h₀ : 0 ≤ z := by linarith
    exact pow_le_pow_left₀ (by positivity) h _
  have hq : 2 ≤ q := by
    have h : (2 : ℝ) ≤ t + 1 + d := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have hcb : 2 * a + 1 ≤ (2 * a + 1) * b := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨ht, ht'.trans (pow_le_pow_right₀ hx' (by unfold C; omega)), hq, ?_⟩
  have h₁ : (1 : ℝ) + d ≤ (z + C) ^ (2 * a) :=
    (show (1 : ℝ) + d ≤ z + C by linarith).trans (le_self_pow₀ hx' (by omega))
  have h₂ : t + 1 + d ≤ (z + C) ^ (2 * a + 1) := calc
    _ ≤ 2 * (z + C) ^ (2 * a) := by linarith
    _ ≤ (z + C) * (z + C) ^ (2 * a) := mul_le_mul_of_nonneg_right
      (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ' _ _).symm
  have h₃ : (2 * a + 1) * d ≤ C :=
    (Nat.mul_le_mul_left _ hdb).trans (by unfold C; omega)
  refine le_trans (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) h₂ d) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hx' h₃

end Chowla.Witness

end

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s : ℕ} {A : Wave.Source} {G : TestFamily}

private theorem inverse_order (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (exp (-t)) (exp (-((t + b) ^ b))) (G (k - 1) ((t + b) ^ b)) := by
  obtain ⟨b, hb, hi⟩ := h.inverse (k - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  exact ⟨b, hb, hi⟩

private theorem inverse_stages (hs : 1 ≤ s) (h : InverseFamily G) :
    ∃ b : ℕ, ∀ j : ℕ, ∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧
      ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
        Sieve.InverseOn (stageOrder (s + 1) j) N (exp (-t)) (exp (-((t + d) ^ d)))
          (G (stageOrder (s + 1) j - 1) ((t + d) ^ d)) := by
  obtain ⟨b₀, h₀, i₀⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s + 1) 0)
  obtain ⟨b₁, h₁, i₁⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s + 1) 1)
  refine ⟨b₀ + b₁, ?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    exact ⟨b₀, h₀, by omega, i₀⟩
  · refine ⟨b₁, h₁, by omega, ?_⟩
    have he : stageOrder (s + 1) j = stageOrder (s + 1) 1 := by simp [stageOrder, hj]
    rw [he]
    exact i₁

/-- A full-interval witness of bounded complexity, with an arbitrary positive
    stage count or the first stage, for the reciprocal weights. -/
theorem source (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀ * B ^ j → exp ((z + C) ^ C) ≤ H₀ → H₀ ^ 2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card : ℝ) * reciprocal P p ≤ exp (2 * z)) →
      ∃ q : ℝ, 2 ≤ q ∧ q ≤ (z + C) ^ C ∧
        Minimax.Witness A.system P (B * H) (reciprocal P)
          (tests (B * H) (G (stageOrder (s + 1) j - 1) q)) (exp (-z)) (exp (-q)) := by
  obtain ⟨c, hc, hd⟩ := hA.direct
  obtain ⟨a, ha, hf⟩ := high_family (Nat.succ_pos s) hc
  obtain ⟨b, hb⟩ := inverse_stages hs hi
  obtain ⟨C, hC, hscale⟩ := source_scale c b ha
  refine ⟨C, hC, ?_⟩
  intro B H H₀ j P z hz hh h₀ hB hP hcap
  obtain ⟨d, hd₀, hdb, hinv⟩ := hb j
  obtain ⟨ht, ht', hq, hq'⟩ := hscale hz hd₀ hdb
  let p := 5 * z + c
  let t := (p + a) ^ a
  let q := (t + 1 + d) ^ d
  have hp : (c : ℝ) ≤ p := by unfold p; linarith
  have hp' : 0 ≤ p := (Nat.cast_nonneg c).trans hp
  have he : exp t ≤ H₀ := (exp_le_exp.mpr ht').trans h₀
  have hhigh : High A.integer P (B * H) (reciprocal P) (stageOrder (s + 1) j)
      (exp (-z)) (exp (-t)) :=
    hf hp' hh he hB hP (exp_pos (2 * z)) (fun _ => Levels.Band.weight_nonneg _ _)
      hcap (hd p hp) (exp_pairing_budget c hz)
  have hH₀ : 0 < H₀ := Nat.cast_pos.mp ((exp_pos t).trans_le he)
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN : 0 < B * H := by rw [hh]; positivity
  refine ⟨q, hq, hq', hhigh.witness ?_⟩
  intro f hfu hn
  refine hinv (t + 1) (by change 2 ≤ t at ht; linarith) (B * H) hN f hfu ?_
  exact lt_of_lt_of_le (exp_lt_exp.mpr (by linarith : -(t + 1) < -t)) hn

/-- When the test family is nested in its complexity parameter, a single
    prescribed complexity suffices. -/
theorem source_mono (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀ * B ^ j → exp ((z + C) ^ C) ≤ H₀ → H₀ ^ 2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card : ℝ) * reciprocal P p ≤ exp (2 * z)) →
      Minimax.Witness A.system P (B * H) (reciprocal P)
        (tests (B * H) (G (stageOrder (s + 1) j - 1) ((z + C) ^ C))) (exp (-z))
          (exp (-((z + C) ^ C))) := by
  obtain ⟨C, hC, h⟩ := source hA hs hi
  refine ⟨C, hC, ?_⟩
  intro B H H₀ j P z hz hh hh₀ hB hP hcap
  obtain ⟨q, hq, hq', hw⟩ := h hz hh hh₀ hB hP hcap
  intro v hv f hfu hp
  obtain ⟨g, ⟨u, hu, hgu⟩, hg⟩ := hw v hv f hfu hp
  exact ⟨g, ⟨u, hmono _ hq hq' u hu, hgu⟩, (exp_le_exp.mpr (neg_le_neg hq')).trans hg⟩

end Chowla.Witness
