/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Caps
public import LeanPool.OrdinaryChowla.Divisors.Choice
public import LeanPool.OrdinaryChowla.Divisors.Period
public import LeanPool.OrdinaryChowla.Divisors.Scales
public import LeanPool.OrdinaryChowla.Divisors.Supply
public import LeanPool.OrdinaryChowla.Divisors.Tags
public import LeanPool.OrdinaryChowla.Divisors.Thresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Families -/

@[expose] public section
noncomputable section

/-! ## Truncation -/

section

open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

lemma center_le_joint (u : Cut) (b : ℕ) (A : Finset ℕ) (U V : ℝ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧ P d z) := by
  apply sum_le_sum
  intro d hd
  apply I_mono u b (bdd_fail _) (bdd_fail _)
  intro X n
  split_ifs <;> grind

lemma center_loss (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (hμ : 0 < mass A)
    (h : losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      ε * b * Q * mass A) :
    I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε * b := by
  let F (z : ℤ) := if U ≤ w A z ∧ w A z ≤ V then (0 : ℝ) else 1
  have hf (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  let G (d : ℕ) : Obs := fun _ n => if d ∣ n then F n else 0
  have hg (d : ℕ) : Bdd (G d) := by
    refine ⟨1, fun X n => ?_⟩
    unfold G
    split
    · exact hf _
    · simp
  have hp (d : ℕ) (hd : d ∈ A) :
      (Q : ℝ) * I u b (G d) ≤ I u b (fun _ n => F ((d : ℤ) * n)) := by
    have hd' := hQ.trans_le (hA d hd).1
    have e := I_progression u b hf hd' 0
    simp only [add_zero, sub_zero, Int.natCast_dvd_natCast] at e
    rw [e]
    change _ ≤ I u (d * b) (G d)
    apply le_trans _ (I_mono_time u (Nat.mul_le_mul_right b (hA d hd).1)
      (hg d) (fun X n => by unfold G F; split_ifs <;> simp))
    apply le_of_eq
    symm
    apply I_period_scale u b Q (Nat.factorial_pos (2 * Q))
      (fun n => if d ∣ n then F n else 0) (hg d)
    intro x
    have he : x + (2 * Q).factorial ≡ x [MOD (2 * Q).factorial] := by
      change (x + (2 * Q).factorial) % (2 * Q).factorial = x % (2 * Q).factorial
      rw [Nat.add_mod_right]
    simp only [he.dvd_iff (Nat.dvd_factorial hd' (hA d hd).2.le), F, w_modEq hQ hA he]
  have hall := (sum_le_sum hp).trans h
  rw [← mul_sum, ← I_sum u b _ G (fun d _ => hg d)] at hall
  have hsum (X n : ℕ) : (∑ d ∈ A, G d X n) =
      (w A n / mass A - W A U V n) * mass A := by
    have he : (∑ d ∈ A, G d X n) = w A n * F n := by
      rw [w_nat, sum_mul]
      apply sum_congr rfl
      intro d hd
      unfold G
      split <;> simp
    rw [he]
    unfold F W
    split
    · simp
    · rw [sub_zero, mul_one, div_mul_cancel₀ _ hμ.ne']
  simp only [hsum] at hall
  have hb : Bdd (fun _ n => w A n / mass A - W A U V n) := by
    refine ⟨A.card / mass A, fun X n => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (W_le ..))]
    exact (sub_le_self _ (W_nonneg ..)).trans (div_le_div_of_nonneg_right (w_le_card ..) hμ.le)
  rw [I_mul_const u b hb, ← mul_assoc] at hall
  have h' := le_of_mul_le_mul_right hall hμ
  rw [mul_comm (ε * b)] at h'
  exact le_of_mul_le_mul_left h' (Nat.cast_pos.mpr hQ)

end Chowla.Divisors

end

/-! ## Room -/

section

open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

/-- Upper threshold for primes at order `m`. -/
def ceilingPrime (m : ℕ) := 16 ^ (m * m)

lemma Ready.space (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    16 * (ceilingPrime (order x) : ℝ) * (D * (ceilingPrime (order x) : ℝ) ^ (order x)) ≤ Q := by
  let m := order x
  let C := ceilingPrime m
  have hD := H.Dpos
  have hm := H.mpos
  have hC : 0 < C := by unfold C ceilingPrime; positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast H.mpos
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have h16 := log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
  have hc : log C = (m : ℝ) ^ 2 * log 16 := by
    unfold C ceilingPrime
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    norm_num [sq]
  have hD' : log D ≤ (m : ℝ) := (log_le_sub_one_of_pos (Nat.cast_pos.mpr hD)).trans
    ((sub_le_self _ zero_le_one).trans (by exact_mod_cast H.m_big.2))
  change 16 * (C : ℝ) * (D * (C : ℝ) ^ m) ≤ Q
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, hc]
  calc
    _ ≤ 50 * (m : ℝ) ^ 3 := by
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hm3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
        nlinarith only [mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      linarith only [hm1, hm2, hm3, h16, hD', mul_le_mul_of_nonneg_left h16 (sq_nonneg (m : ℝ)),
        mul_le_mul_of_nonneg_left h16 (show 0 ≤ (m : ℝ) ^ 3 by positivity)]
    _ ≤ exp (7 * x / 10) * exp (3 * x / 10) := by
      have he : 50 ≤ exp (7 * x / 10) := by linarith only [H.xbig, add_one_le_exp (7 * x / 10)]
      have he' : (m : ℝ) ^ 3 ≤ exp (3 * x / 10) := by
        rw [show 3 * x / 10 = (↑(3 : ℕ) : ℝ) * (x / 10) by norm_num; ring, exp_natCast_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) (order_bound x) 3
      exact mul_le_mul he he' (by positivity) (by positivity)
    _ = log Q := by
      rw [← exp_add, show 7 * x / 10 + 3 * x / 10=x by ring, hx, exp_log (log_pos hQ1)]

lemma Ready.pools (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    ∃ S : Finset ℕ, Room Q D (order x) (ceilingPrime (order x)) S ∧
      slope * x ≤ mass S ∧ mass S ≤ slope * x + 1 := by
  obtain ⟨hs, -, hlog⟩ := H.supply
  obtain ⟨S, hp, hlo, hhi⟩ := small_supply H.m_big.1 (show 0 < slope * x by linarith) hlog
  have h8 := H.m_big.1
  have hm : order x ≤ order x * order x := Nat.le_mul_self _
  have hm' : order x < 16 ^ (order x) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by norm_num) _)
  have hd : D ≤ 16 ^ (order x) := H.m_big.2.trans hm'.le
  refine ⟨S, ⟨H.Dpos, hd.trans (Nat.pow_le_pow_right (by norm_num) hm), ?_, H.space hQ hx, ?_⟩,
    hlo, hhi⟩
  · exact le_trans (by norm_num : 100000000 ≤ (16 : ℕ) ^ 8)
      (Nat.pow_le_pow_right (by norm_num) (h8.trans hm))
  · intro p hp'
    obtain ⟨p₁, p₂, p₃⟩ := hp p hp'
    have h16 : 16 ≤ 16 ^ (order x) := by
      simpa using Nat.pow_le_pow_right (n:=16) (by norm_num) (show 1 ≤ order x by omega)
    exact ⟨p₁, h16.trans_lt p₂, hd.trans_lt p₂, (hm'.trans p₂).le, p₃⟩

end Chowla.Divisors

end

/-! ## Assemble -/

section

open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

variable {D Q : ℕ} {γ δ x : ℝ} {S : Finset ℕ}

lemma Ready.tilt (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope * x ≤ mass S) :
    0 < mass (family Q D (order x) S) ∧
      log (1 / mass (family Q D (order x) S)) ≤ (log Q) ^ (1 / 5 : ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hlo := elementary_lower S H.mpos (H.supply.1.trans hs)
    (fun p hp => (R.small p hp).2.2.2.1)
  have he := hlo.trans R.mass_lower
  have hμ : 0 < mass (family Q D (order x) S) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 16 * D * log Q by positivity) h
    exact (not_lt.mpr (he.trans h')) (by positivity)
  refine ⟨hμ, (log_le_log (by positivity) ?_).trans (H.allowance hQ hx)⟩
  rw [div_le_iff₀ hμ]
  rw [inv_pow, ← one_div, div_le_iff₀ (by positivity)] at he
  exact he.trans (le_of_eq (by ring))

lemma Ready.bounds (H : Ready D γ δ x)
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope * x ≤ mass S) (hs' : mass S ≤ slope * x + 1) :
    Bounds (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      Q D (order x) (lower x γ) (upper x γ) (γ * x) (exp (2 * x)) (bot x γ) (top x γ) where
  qpos := R.qpos
  span _d hd := (R.output hd).1
  tagged _d hd := (R.output hd).2
  sep := R.sep
  mpos := H.mpos
  tpos := mul_pos H.gpos H.xpos
  zpos := exp_pos _
  ulo := (exp_pos _).le
  jlo := H.left.2.trans hs
  lhi := (add_le_add hs' le_rfl).trans H.right.1
  vhi := H.upper_cap

lemma Ready.tiny (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs' : mass S ≤ slope * x + 1) :
    Tiny (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      (order x) (lower x γ) (γ * x) (exp (2 * x)) (bot x γ) δ := by
  have hs := hs'.trans H.supply.2.1
  refine ⟨H.dpos.le, H.freq_cap hs, H.extra_cap ?_, ?_⟩
  · have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
    rw [hx, exp_log (log_pos hQ1)]
    apply mass_le_harmonic
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := mem_filter.mp hr
    exact ⟨hr₂.pos, (mem_Ioc.mp hr₁).2⟩
  · have h0 : 0 ≤ bot x γ := (exp_pos _).le
    have hm := mass_nonneg S
    have hμ := mass_nonneg (family Q D (order x) S)
    have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
    have hlog := log_pos hQ1
    have h1 := mul_le_mul_of_nonneg_left R.mass_lower h0
    have h2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hs (show 0 ≤ (order x : ℝ) by positivity)) (lower x γ)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    apply h3.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.rare_cap hQ hx) hμ)
    exact le_of_eq (by ring)

end Chowla.Divisors

end

open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

/-- Tagged families at all sufficiently large scales. The loss estimate holds
simultaneously in every ordinary cutoff law and at every integer prefix.
The center loss is stated separately in the original normalization. -/
theorem families (J : Finset ℚ) (D : ℕ)
    (hJ : ∀ s ∈ J, (↑⌊(D : ℚ) * s⌋ : ℚ) = D * s) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < c → ∀ η : ℝ, 0 < η →
    ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
      (∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) ∧ (∀ d ∈ A, D ∣ d) ∧
      0 < mass A ∧ log (1 / mass A) ≤ (log Q) ^ (1 / 5 : ℝ) * log (log Q) ∧
      (∀ u b, losses u b A (fun d z =>
        (exp ((c - γ) * log (log Q) ^ 2) ≤ w A z ∧ w A z ≤ exp ((c + γ) * log (log Q) ^ 2)) ∧
          (∀ s ∈ J, exp ((c - γ) * log (log Q) ^ 2) ≤ wPlus A D (z + ⌊(d : ℚ) * s⌋)))
          ≤ η * b * Q * mass A) ∧
      (∀ u b, I u b (fun _ n => w A n / mass A -
        W A (exp ((c - γ) * log (log Q) ^ 2)) (exp ((c + γ) * log (log Q) ^ 2)) n) ≤ η * b) := by
  refine ⟨rate, rate_pos, ?_⟩
  intro γ hγ hg η hη
  let δ : ℝ := η / (8 + 4 * (J.card : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (8 + 4 * (J.card : ℝ)) * δ ≤ η := by
    unfold δ
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hll.eventually (eventually_ready hD hγ hg hδ)] with Q hQ H
  let x := log (log Q)
  obtain ⟨S, hR, hlo, hhi⟩ := H.pools hQ rfl
  obtain ⟨hμ, hl⟩ := H.tilt hQ rfl hR hlo
  have hb := H.bounds hR hlo hhi
  have ht := H.tiny hQ rfl hR hhi
  let A := family Q D (order x) S
  have hc (u : Cut) (b : ℕ) := hb.choices u b hJ ht he
  refine ⟨A, hb.span, fun d hd => (hb.tagged d hd).full, hμ, hl, hc, ?_⟩
  intro u b
  exact center_loss u b hb.qpos hb.span hμ
    ((center_le_joint u b A (bot x γ) (top x γ)
      (fun d z => ∀ s ∈ J, bot x γ ≤ wPlus A D (z + ⌊(d : ℚ) * s⌋))).trans (hc u b))

end Chowla.Divisors
