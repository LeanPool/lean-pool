/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnIA

/-!
# Tuned angles: arithmetic of digits

Paper proof: `notes-review/TunRays-proof.md`, section I. `T n A B a M` is the angle with the
periodic expansion `C(a 0) C(a 1) … C(a (M-1))` in base `2^n`, where `C 0 = A`, `C 1 = B`. With `t
= A/(2^n-1)`, `t' = B/(2^n-1)`:
* `T_step`: `2^n T(a) = C(a 0) + T(shift a)`; `T_mem`: `T(a)` is in `[t, t + ℓ/2^n]` or in `[t' -
  ℓ/2^n, t']`, for `a 0 = 0` or `1`;
* `T_mono`: the order of the angles does not depend on `n, A, B` (the tuning map of angles is
  monotone);
* `digits`: an angle all of whose images under `2^n` are in the two intervals is `T(a)`;
* `bin`: every angle in `(0, 1)` that is periodic under doubling is `T 1 0 1 a M`.
-/

@[expose] public section

open Set

noncomputable section
namespace MLC.TnI

/-- the number with the digits `C(a 0) … C(a (m-1))` in base `2^n` -/
def dg (n A B : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ n * dg n A B a m + if a m = 0 then A else B

/-- the angle with the period `C(a 0) … C(a (M-1))` -/
def T (n A B : ℕ) (a : ℕ → ℕ) (M : ℕ) : ℝ := dg n A B a M / (2 ^ (n * M) - 1)

/-- sequences of digits `0`, `1` of period `M` -/
structure Dg (a : ℕ → ℕ) (M : ℕ) : Prop where
  pos : 0 < M
  bit : ∀ i, a i = 0 ∨ a i = 1
  per : ∀ i, a (i + M) = a i

/-- the sequence without its first `i` digits -/
def sh (a : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := fun j => a (i + j)

variable {n A B M : ℕ} {a b : ℕ → ℕ} {t t' : ℝ}

lemma Dg.sh (h : Dg a M) (i : ℕ) : Dg (sh a i) M :=
  ⟨h.pos, fun j => h.bit _, fun j => by simp only [TnI.sh]; rw [← add_assoc, h.per]⟩

lemma sh_sh (a : ℕ → ℕ) (i j : ℕ) : sh (sh a i) j = sh a (i + j) :=
  funext fun k => by simp only [sh, add_assoc]

lemma sh_zero (a : ℕ → ℕ) : sh a 0 = a := funext fun k => by simp [sh]

lemma Dg.sh_M (h : Dg a M) : TnI.sh a M = a :=
  funext fun j => by simp only [TnI.sh]; rw [add_comm, h.per]

lemma dg_front (m : ℕ) :
    dg n A B a (m + 1) = 2 ^ (n * m) * (if a 0 = 0 then A else B) + dg n A B (sh a 1) m :=
  by
  induction m with
  | zero => simp [dg]
  | succ m ih => rw [dg, ih, dg]; simp only [sh, add_comm 1 m]; ring

lemma dig_eq (a : ℕ → ℕ) (ha : ∀ i, a i = 0 ∨ a i = 1) (m : ℕ) : dg 1 0 1 a m = dig a m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dg, dig, ih]; rcases ha m with h | h <;> simp [h]

lemma one_lt_Q (hn : 0 < n) (hM : 0 < M) : (1 : ℝ) < 2 ^ (n * M) :=
  one_lt_pow₀ one_lt_two (Nat.mul_pos hn hM).ne'

/-- the angles of one digit -/
structure Ends (n A B : ℕ) (t t' : ℝ) : Prop where
  hn : 0 < n
  lt : t < t'
  len : t' - t ≤ 1
  A_eq : (A : ℝ) = (2 ^ n - 1) * t
  B_eq : (B : ℝ) = (2 ^ n - 1) * t'

lemma ends01 : Ends 1 0 1 0 1 := ⟨one_pos, one_pos, by norm_num, by norm_num, by norm_num⟩

lemma T_step (hn : 0 < n) (h : Dg a M) :
    2 ^ n * T n A B a M = (if a 0 = 0 then (A : ℝ) else B) + T n A B (sh a 1) M :=
  by
  have h1 := dg_front (n := n) (A := A) (B := B) (a := a) M
  rw [dg, show a M = a 0 by simpa using h.per 0] at h1
  have hQ := one_lt_Q hn h.pos
  have h2 :
    (2 : ℝ) ^ n * dg n A B a M + (if a 0 = 0 then (A : ℝ) else B) =
      2 ^ (n * M) * (if a 0 = 0 then (A : ℝ) else B) + dg n A B (sh a 1) M :=
    by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ (n * M) - 1 ≠ 0 := (sub_pos.2 hQ).ne'
  rw [T, T]; field_simp; linear_combination h2

section
variable (E : Ends n A B t t')
include E

lemma dg_bd (m : ℕ) :
    t * (2 ^ (n * m) - 1) ≤ dg n A B a m ∧ (dg n A B a m : ℝ) ≤ t' * (2 ^ (n * m) - 1) :=
  by
  have hQ : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  have hlt := E.lt; have eA := E.A_eq; have eB := E.B_eq
  induction m with
  | zero => simp [dg]
  | succ m
    ih =>
    have e : (2 : ℝ) ^ (n * (m + 1)) = 2 ^ n * 2 ^ (n * m) := by rw [← pow_add]; congr 1; ring
    have h1 :
      (2 ^ n - 1) * t ≤ (if a m = 0 then (A : ℝ) else B) ∧
        (if a m = 0 then (A : ℝ) else B) ≤ (2 ^ n - 1) * t' :=
      by
      split_ifs
      · rw [eA]; exact ⟨le_rfl, by nlinarith⟩
      · rw [eB]; exact ⟨by nlinarith, le_rfl⟩
    rw [dg, e]; push_cast
    constructor <;> nlinarith [ih.1, ih.2, h1.1, h1.2]

lemma T_bd (h : Dg a M) : T n A B a M ∈ Icc t t' := by
  have h1 := sub_pos.2 (one_lt_Q E.hn h.pos)
  obtain ⟨h2, h3⟩ := dg_bd E (a := a) M
  exact ⟨by rw [T, le_div_iff₀ h1]; exact h2, by rw [T, div_le_iff₀ h1]; exact h3⟩

/-- the interval of the first digit -/
lemma T_mem (h : Dg a M) :
    (a 0 = 0 → T n A B a M ∈ Icc t (t + (t' - t) / 2 ^ n)) ∧
      (a 0 = 1 → T n A B a M ∈ Icc (t' - (t' - t) / 2 ^ n) t') :=
  by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := T_step (A := A) (B := B) E.hn h
  have h2 := T_bd E (h.sh 1)
  have h3 := T_bd E h
  have eA := E.A_eq; have eB := E.B_eq
  refine ⟨fun h0 => ⟨h3.1, ?_⟩, fun h0 => ⟨?_, h3.2⟩⟩
  · rw [ite_eq_left h0, eA] at h1
    have h4 : 2 ^ n * T n A B a M ≤ 2 ^ n * (t + (t' - t) / 2 ^ n) := by
      rw [h1, mul_add, mul_div_cancel₀ _ p.ne']; linarith [h2.2]
    exact le_of_mul_le_mul_left h4 p
  · rw [ite_eq_right (by omega), eB] at h1
    have h4 : 2 ^ n * (t' - (t' - t) / 2 ^ n) ≤ 2 ^ n * T n A B a M := by
      rw [h1, mul_sub, mul_div_cancel₀ _ p.ne']; linarith [h2.1]
    exact le_of_mul_le_mul_left h4 p

lemma T_iter (h : Dg a M) (i : ℕ) :
    ∃ k : ℤ, 2 ^ (n * i) * T n A B a M + k = T n A B (sh a i) M := by
  induction i with
  | zero => exact ⟨0, by simp [sh_zero]⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 := T_step (A := A) (B := B) E.hn (h.sh i)
    rw [sh_sh, ← hk] at h1
    refine ⟨2 ^ n * k - if sh a i 0 = 0 then (A : ℤ) else B, ?_⟩
    have e : (2 : ℝ) ^ (n * (i + 1)) = 2 ^ n * 2 ^ (n * i) := by rw [← pow_add]; congr 1; ring
    rw [e]; push_cast; linear_combination h1

lemma T_per (h : Dg a M) : ∃ k : ℤ, 2 ^ (n * M) * T n A B a M = T n A B a M + k := by
  obtain ⟨k, hk⟩ := T_iter E h M
  rw [h.sh_M] at hk
  exact ⟨-k, by push_cast; linarith⟩

/-- the end `t'` occurs only for the constant sequence `1` -/
lemma T_eq_right (h : Dg a M) (e : T n A B a M = t') : ∀ i, a i = 1 := by
  have p : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  have eA := E.A_eq; have eB := E.B_eq; have hlt := E.lt
  have hs : ∀ i, T n A B (sh a i) M = t' → a i = 1 ∧ T n A B (sh a (i + 1)) M = t' := fun i e => by
    have h1 := T_step (A := A) (B := B) E.hn (h.sh i)
    have h2 := (T_bd E (h.sh (i + 1))).2
    rw [e, sh_sh] at h1
    by_cases h0 : sh a i 0 = 0
    · rw [ite_eq_left h0, eA] at h1; nlinarith
    · rw [ite_eq_right h0, eB] at h1
      exact ⟨(h.bit i).resolve_left (by simpa [sh] using h0), by linarith⟩
  have key : ∀ i, T n A B (sh a i) M = t' := fun i => by
    induction i with
    | zero => rw [sh_zero]; exact e
    | succ i ih => exact (hs i ih).2
  exact fun i => (hs i (key i)).1

/-- the end `t` occurs only for the constant sequence `0` -/
lemma T_eq_left (h : Dg a M) (e : T n A B a M = t) : ∀ i, a i = 0 := by
  have p : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  have eA := E.A_eq; have eB := E.B_eq; have hlt := E.lt
  have hs : ∀ i, T n A B (sh a i) M = t → a i = 0 ∧ T n A B (sh a (i + 1)) M = t := fun i e => by
    have h1 := T_step (A := A) (B := B) E.hn (h.sh i)
    have h2 := (T_bd E (h.sh (i + 1))).1
    rw [e, sh_sh] at h1
    by_cases h0 : sh a i 0 = 0
    · rw [ite_eq_left h0, eA] at h1
      exact ⟨by simpa [sh] using h0, by linarith⟩
    · rw [ite_eq_right h0, eB] at h1; nlinarith
  have key : ∀ i, T n A B (sh a i) M = t := fun i => by
    induction i with
    | zero => rw [sh_zero]; exact e
    | succ i ih => exact (hs i ih).2
  exact fun i => (hs i (key i)).1

omit E in
lemma sh_not (h : Dg a M) {d : ℕ} (h1 : ¬∀ i, a i = d) (i : ℕ) : ¬∀ j, sh a i j = d :=
  fun h2 =>
  h1 fun j => by
    have h3 := h2 (j + i * M - i)
    have h5 : i ≤ i * M := Nat.le_mul_of_pos_right i h.pos
    simp only [sh] at h3
    rw [show i + (j + i * M - i) = j + i * M by omega] at h3
    have h6 : ∀ k, a (j + k * M) = a j := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [add_mul, one_mul, ← add_assoc, h.per, ih]
    rwa [h6] at h3

/-- lexicographic order gives the order of the angles -/
lemma T_lt_of (ha : Dg a M) (hb : Dg b M) (h1 : ¬∀ i, a i = 1) {i : ℕ}
    (hi : ∀ j < i, a j = b j) (h2 : a i = 0) (h3 : b i = 1) : T n A B a M < T n A B b M :=
  by
  have p : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  have eA := E.A_eq; have eB := E.B_eq; have hlt := E.lt
  induction i generalizing a b with
  | zero =>
    have a1 := T_step (A := A) (B := B) E.hn ha
    have b1 := T_step (A := A) (B := B) E.hn hb
    rw [ite_eq_left h2, eA] at a1
    rw [ite_eq_right (by omega), eB] at b1
    have a3 : T n A B (sh a 1) M < t' :=
      (T_bd E (ha.sh 1)).2.lt_of_ne fun e => sh_not ha h1 1 (T_eq_right E (ha.sh 1) e)
    have b2 := (T_bd E (hb.sh 1)).1
    have p2 : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) E.hn
    nlinarith
  | succ i
    ih =>
    have h4 : T n A B (sh a 1) M < T n A B (sh b 1) M :=
      ih (ha.sh 1) (hb.sh 1) (sh_not ha h1 1)
        (fun j hj => by simp only [sh]; exact hi _ (by omega))
        (by simp only [sh]; rw [add_comm]; exact h2)
        (by simp only [sh]; rw [add_comm]; exact h3)
    have a1 := T_step (A := A) (B := B) E.hn ha
    have b1 := T_step (A := A) (B := B) E.hn hb
    rw [hi 0 (by omega)] at a1
    nlinarith

end

/-- different sequences: the first difference -/
lemma first_diff (ha : Dg a M) (hb : Dg b M) (h : a ≠ b) :
    ∃ i, (∀ j < i, a j = b j) ∧ ((a i = 0 ∧ b i = 1) ∨ (a i = 1 ∧ b i = 0)) := by
  classical
  have h1 : ∃ i, a i ≠ b i := Function.ne_iff.1 h
  refine ⟨Nat.find h1, fun j hj => not_not.1 (Nat.find_min h1 hj), ?_⟩
  have h2 := Nat.find_spec h1
  rcases ha.bit (Nat.find h1) with h3 | h3 <;> rcases hb.bit (Nat.find h1) with h4 | h4
  · exact absurd (h3.trans h4.symm) h2
  · exact Or.inl ⟨h3, h4⟩
  · exact Or.inr ⟨h3, h4⟩
  · exact absurd (h3.trans h4.symm) h2

/-- **The order of the tuned angles is the order of the angles.** -/
theorem T_mono {n' A' B' : ℕ} {s s' : ℝ} (E : Ends n A B t t') (E' : Ends n' A' B' s s')
    (ha : Dg a M) (hb : Dg b M) (h1 : ¬∀ i, a i = 1) (h2 : ¬∀ i, b i = 1)
    (h : T n A B a M < T n A B b M) : T n' A' B' a M < T n' A' B' b M :=
  by
  have hne : a ≠ b := fun e => h.ne (by rw [e])
  obtain ⟨i, hi, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := first_diff ha hb hne
  · exact T_lt_of E' ha hb h1 hi h3 h4
  · exact absurd (T_lt_of E hb ha h2 (fun j hj => (hi j hj).symm) h4 h3) h.le.not_gt

/-- `T` is injective -/
lemma T_inj (E : Ends n A B t t') (ha : Dg a M) (hb : Dg b M) (h1 : ¬∀ i, a i = 1)
    (h2 : ¬∀ i, b i = 1) (h : T n A B a M = T n A B b M) : a = b :=
  by
  by_contra hne
  obtain ⟨i, hi, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := first_diff ha hb hne
  · exact (T_lt_of E ha hb h1 hi h3 h4).ne h
  · exact (T_lt_of E hb ha h2 (fun j hj => (hi j hj).symm) h4 h3).ne' h

/-- **An angle whose images under `2^n` stay in the two intervals has digits.** -/
theorem digits (E : Ends n A B t t') (hM : 0 < M) {θ : ℝ} (hθ : θ ∈ Icc t t')
    (hlt : t' - t < 1) (hper : ∃ k : ℤ, 2 ^ (n * M) * θ = θ + k)
    (h :
      ∀ i,
        ∃ k : ℤ,
          2 ^ (n * i) * θ + k ∈ Icc t (t + (t' - t) / 2 ^ n) ∨
            2 ^ (n * i) * θ + k ∈ Icc (t' - (t' - t) / 2 ^ n) t') :
    ∃ a, Dg a M ∧ θ = T n A B a M := by
  classical
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have p1 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  have hL : 0 < (t' - t) / 2 ^ n := div_pos (sub_pos.2 E.lt) p
  have hL2 : (t' - t) / 2 ^ n < t' - t := div_lt_self (sub_pos.2 E.lt) p1
  choose k hk using h
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = 2 ^ (n * i) * θ + k i := ⟨_, fun _ => rfl⟩
  have hk' :
    ∀ i, s i ∈ Icc t (t + (t' - t) / 2 ^ n) ∨ s i ∈ Icc (t' - (t' - t) / 2 ^ n) t' :=
    fun i => by rw [hs]; exact hk i
  have hs1 : ∀ i, s i ∈ Icc t t' := fun i =>
    by
    rcases hk' i with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], h.2⟩
  have huniq : ∀ {x y : ℝ} {m : ℤ}, x ∈ Icc t t' → y ∈ Icc t t' → x = y + m → x = y :=
    fun {x y m} hx hy e =>
    by
    have h1 : (-1 : ℝ) < m := by linarith [hx.1, hy.2]
    have h2 : (m : ℝ) < 1 := by linarith [hx.2, hy.1]
    have h3 : m = 0 := by
      have h1 : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [e, h3]; simp
  obtain ⟨a, ha⟩ :
    ∃ a : ℕ → ℕ, ∀ i, a i = if s i ∈ Icc t (t + (t' - t) / 2 ^ n) then 0 else 1 :=
    ⟨_, fun _ => rfl⟩
  have ha0 : ∀ i, a i = 0 → s i ∈ Icc t (t + (t' - t) / 2 ^ n) := fun i h => by
    by_contra h1; rw [ha, ite_eq_right h1] at h; exact one_ne_zero h
  have ha1 : ∀ i, a i = 1 → s i ∈ Icc (t' - (t' - t) / 2 ^ n) t' := fun i h =>
    (hk' i).resolve_left fun h1 => by rw [ha, ite_eq_left h1] at h; exact zero_ne_one h
  have hsM : ∀ i, s (i + M) = s i := fun i =>
    by
    obtain ⟨m, hm⟩ := hper
    refine huniq (m := 2 ^ (n * i) * m + k (i + M) - k i) (hs1 _) (hs1 _) ?_
    rw [hs, hs, show n * (i + M) = n * i + n * M by ring, pow_add, mul_assoc, hm];
    push_cast; ring
  have hD : Dg a M :=
    ⟨hM, fun i => by rw [ha]; split_ifs <;> simp, fun i => by rw [ha, ha, hsM]⟩
  have hstep : ∀ i, 2 ^ n * s i = (if a i = 0 then (A : ℝ) else B) + s (i + 1) := fun i =>
    by
    have e : s (i + 1) = 2 ^ n * s i + ((k (i + 1) - 2 ^ n * k i : ℤ) : ℝ) := by
      rw [hs, hs, show n * (i + 1) = n + n * i by ring, pow_add]; push_cast; ring
    have eA := E.A_eq; have eB := E.B_eq
    split_ifs with h0
    · have h1 := ha0 i h0
      have h2 : 2 ^ n * s i - A ∈ Icc t t' :=
        by
        rw [eA]
        have h3 := mul_le_mul_of_nonneg_left h1.1 p.le;
        have h4 := mul_le_mul_of_nonneg_left h1.2 p.le
        rw [mul_add, mul_div_cancel₀ _ p.ne'] at h4
        constructor <;> linarith
      have :=
        huniq (m := A + (k (i + 1) - 2 ^ n * k i)) (hs1 (i + 1)) h2
          (by rw [e]; push_cast; ring)
      linarith
    · have h1 := ha1 i ((hD.bit i).resolve_left h0)
      have h2 : 2 ^ n * s i - B ∈ Icc t t' :=
        by
        rw [eB]
        have h3 := mul_le_mul_of_nonneg_left h1.1 p.le;
        have h4 := mul_le_mul_of_nonneg_left h1.2 p.le
        rw [mul_sub, mul_div_cancel₀ _ p.ne'] at h3
        constructor <;> linarith
      have :=
        huniq (m := B + (k (i + 1) - 2 ^ n * k i)) (hs1 (i + 1)) h2
          (by rw [e]; push_cast; ring)
      linarith
  have hs0 : s 0 = θ := by
    refine huniq (m := k 0) (hs1 0) hθ ?_
    rw [hs];
    simp
      -- the difference is multiplied by `2^n` in each step
  have hdiff : ∀ i, s i - T n A B (sh a i) M = 2 ^ (n * i) * (θ - T n A B a M) := fun i =>
    by
    induction i with
    | zero => rw [sh_zero, hs0]; simp
    | succ i ih =>
      have h1 := T_step (A := A) (B := B) E.hn (hD.sh i)
      rw [sh_sh, show sh a i 0 = a i by simp [sh]] at h1
      have h2 := hstep i
      rw [show n * (i + 1) = n + n * i by ring, pow_add]
      linear_combination h1 - h2 + 2 ^ n * ih
  refine ⟨a, hD, ?_⟩
  have h1 := hdiff M
  rw [hD.sh_M, show s M = s 0 by simpa using hsM 0, hs0] at h1
  have h2 := one_lt_Q E.hn hM
  have h3 : (2 ^ (n * M) - 1) * (θ - T n A B a M) = 0 := by linear_combination -h1
  have := (mul_eq_zero.1 h3).resolve_left (sub_pos.2 h2).ne'
  linarith

/-- **Binary digits of a periodic angle.** -/
theorem bin (hM : 0 < M) {u : ℝ} (h0 : 0 < u) (h1 : u < 1)
    (hper : ∃ k : ℤ, 2 ^ M * u = u + k) : ∃ a, Dg a M ∧ u = T 1 0 1 a M := by
  classical
  obtain ⟨k, hk⟩ := hper
  have h2 : (1 : ℝ) < 2 ^ M := one_lt_pow₀ one_lt_two hM.ne'
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hk1 : (k : ℝ) < 2 ^ M - 1 := by
    nlinarith
      -- the digits of the integer `k`
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := Int.eq_ofNat_of_zero_le (by exact_mod_cast hk0.le)
  have hj : j < 2 ^ M :=
    by
    have h3 : (j : ℝ) < 2 ^ M := by push_cast at hk1; linarith
    exact_mod_cast h3
  have hex :
    ∀ M j : ℕ, j < 2 ^ M → ∃ a : ℕ → ℕ, (∀ i, a i = 0 ∨ a i = 1) ∧ dg 1 0 1 a M = j :=
    fun M => by
    induction M with
    | zero => intro j hj; exact ⟨fun _ => 0, fun _ => Or.inl rfl,
      by simp only [dg]; rw [pow_zero] at hj; omega⟩
    | succ M ih =>
      intro j hj
      obtain ⟨a, a1, a2⟩ := ih (j / 2) (by rw [pow_succ] at hj; omega)
      have hcg :
        ∀ m ≤ M, dg 1 0 1 (fun i => if i = M then j % 2 else a i) m = dg 1 0 1 a m :=
        fun m => by
        induction m with
        | zero => intro _; rfl
        | succ m ih' =>
          intro hm
          rw [dg, dg, ih' (by omega)]
          rw [ite_eq_right (show m ≠ M by omega)]
      refine ⟨fun i => if i = M then j % 2 else a i, fun i => ?_, ?_⟩
      · simp only; split_ifs
        · omega
        · exact a1 i
      · rw [dg, hcg M le_rfl, a2]; simp only [ite_true]
        split_ifs <;> omega
  obtain ⟨a, a1, a2⟩ := hex M j hj
  have hcg : ∀ m ≤ M, dg 1 0 1 (fun i => a (i % M)) m = dg 1 0 1 a m := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih' =>
      intro hm
      rw [dg, dg, ih' (by omega)]
      rw [Nat.mod_eq_of_lt (by omega : m < M)]
  refine
    ⟨fun i => a (i % M), ⟨hM, fun i => a1 _, fun i => by simp only [Nat.add_mod_right]⟩, ?_⟩
  rw [T, hcg M le_rfl, a2, one_mul, eq_div_iff (sub_pos.2 h2).ne']
  push_cast at hk; linarith

end MLC.TnI
