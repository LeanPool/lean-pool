/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnIB

/-! # From `d` to `τ(d)`, III: the angle of a sequence of digits

Paper proof: `notes-review/Trans-proof.md`, section 4. For a sequence `a` of digits `S n A B a = ∑
D(a_i) / 2^(n(i+1))`, `D 0 = A`, `D 1 = B`; `S 1 0 1 a` is the binary number with the digits `a`.
* `S_dg`: for a periodic sequence it is the angle `TnI.T`; `S_iter`: the action of `2^(ni)`;
* **`S_mono`**: `S 1 0 1 a < S 1 0 1 b` implies `S n A B a < S n A B b`;
* `exists_pre`: a rational angle has a preperiodic sequence of digits. -/

@[expose] public section

open Set Filter Topology

noncomputable section
namespace MLC.Tr
open MLC.TnI

variable {n A B : ℕ} {t t' : ℝ} {a b : ℕ → ℕ} {M m : ℕ}

/-- the value of a digit -/
def dv (A B : ℕ) (x : ℕ) : ℝ := if x = 0 then (A : ℝ) else B

/-- the angle of a sequence of digits -/
def S (n A B : ℕ) (a : ℕ → ℕ) : ℝ := ∑' i, dv A B (a i) / 2 ^ (n * (i + 1))

lemma S_sum (hn : 0 < n) (a : ℕ → ℕ) : Summable fun i => dv A B (a i) / 2 ^ (n * (i + 1)) :=
  by
  have h1 : Summable fun i : ℕ => ((A : ℝ) + B) * (1 / 2) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) h1
  · unfold dv; positivity
  · have h2 : dv A B (a i) ≤ (A : ℝ) + B :=
      by
      unfold dv; split_ifs
      · linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
      · linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
    have h3 : (2 : ℝ) ^ i ≤ 2 ^ (n * (i + 1)) := pow_le_pow_right₀ one_le_two (by nlinarith)
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) h2 (by positivity) h3

lemma S_step (hn : 0 < n) (a : ℕ → ℕ) :
    2 ^ n * S n A B a = dv A B (a 0) + S n A B (sh a 1) :=
  by
  have h2 :
    ∀ i,
      dv A B (a (i + 1)) / 2 ^ (n * (i + 1 + 1)) =
        (1 / 2 ^ n) * (dv A B (sh a 1 i) / 2 ^ (n * (i + 1))) :=
    fun i => by
    rw [show n * (i + 1 + 1) = n + n * (i + 1) by ring, pow_add, sh, add_comm 1 i];
    field_simp
  have h1 := (S_sum (A := A) (B := B) hn a).tsum_eq_zero_add
  rw [S, h1]
  simp only [h2]
  rw [tsum_mul_left, ← S, zero_add, mul_one]; field_simp

lemma S_iter' (hn : 0 < n) (a : ℕ → ℕ) (i : ℕ) :
    2 ^ (n * i) * S n A B a = dg n A B a i + S n A B (sh a i) := by
  induction i with
  | zero => simp [dg, sh_zero]
  | succ i ih =>
    have h1 := S_step (A := A) (B := B) hn (sh a i)
    rw [sh_sh, show sh a i 0 = a i by simp [sh]] at h1
    rw [show n * (i + 1) = n + n * i by ring, pow_add, mul_assoc, ih, mul_add, h1, dg, dv]
    push_cast; split_ifs <;> ring

lemma S_iter (hn : 0 < n) (a : ℕ → ℕ) (i : ℕ) :
    ∃ k : ℤ, 2 ^ (n * i) * S n A B a + k = S n A B (sh a i) :=
  ⟨-dg n A B a i, by rw [S_iter' hn]; push_cast; ring⟩

/-- the angle of a periodic sequence -/
lemma S_dg (hn : 0 < n) (h : Dg a m) : S n A B a = T n A B a m := by
  have h1 := S_iter' (A := A) (B := B) hn a m
  have hQ := one_lt_Q hn h.pos
  rw [h.sh_M] at h1
  rw [T, eq_div_iff (sub_pos.2 hQ).ne']; linarith

lemma S_const (hn : 0 < n) {x : ℝ} {d : ℕ} (hx : dv A B d = (2 ^ n - 1) * x) :
    S n A B (fun _ => d) = x :=
  by
  have h1 := S_step (A := A) (B := B) hn fun _ => d
  have h2 : sh (fun _ => d) 1 = fun _ => d := rfl
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  rw [h2, hx] at h1
  exact mul_left_cancel₀ (sub_pos.2 h3).ne' (by linarith)

section
variable (E : Ends n A B t t')
include E

lemma dv_lt : (A : ℝ) < B := by
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two E.hn.ne'
  rw [E.A_eq, E.B_eq]; exact mul_lt_mul_of_pos_left E.lt (sub_pos.2 h3)

lemma S0 : S n A B (fun _ => 0) = t := S_const E.hn (by simp [dv, E.A_eq])
lemma S1 : S n A B (fun _ => 1) = t' := S_const E.hn (by simp [dv, E.B_eq])

lemma dv_bd (x : ℕ) : (A : ℝ) ≤ dv A B x ∧ dv A B x ≤ B := by
  have := dv_lt E
  unfold dv; split_ifs <;> constructor <;> linarith

lemma S_ge (a : ℕ → ℕ) : t ≤ S n A B a :=
  by
  rw [← S0 E]
  exact
    (S_sum E.hn _).tsum_le_tsum
      (fun i =>
        div_le_div_of_nonneg_right (by simpa [dv] using (dv_bd E (a i)).1) (by positivity))
      (S_sum E.hn _)

lemma S_le (a : ℕ → ℕ) : S n A B a ≤ t' :=
  by
  rw [← S1 E]
  exact
    (S_sum E.hn _).tsum_le_tsum
      (fun i =>
        div_le_div_of_nonneg_right (by simpa [dv] using (dv_bd E (a i)).2) (by positivity))
      (S_sum E.hn _)

lemma S_gt (h : ¬∀ i, a i = 0) : t < S n A B a :=
  by
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [← S0 E]
  exact
    (S_sum E.hn _).tsum_lt_tsum (i := i)
      (fun i =>
        div_le_div_of_nonneg_right (by simpa [dv] using (dv_bd E (a i)).1) (by positivity))
      (div_lt_div_of_pos_right (by simpa [dv, hi] using dv_lt E) (by positivity))
      (S_sum E.hn _)

lemma S_lt (h : ∃ i, a i = 0) : S n A B a < t' :=
  by
  obtain ⟨i, hi⟩ := h
  rw [← S1 E]
  exact
    (S_sum E.hn _).tsum_lt_tsum (i := i)
      (fun i =>
        div_le_div_of_nonneg_right (by simpa [dv] using (dv_bd E (a i)).2) (by positivity))
      (div_lt_div_of_pos_right (by simpa [dv, hi] using dv_lt E) (by positivity))
      (S_sum E.hn _)

/-- the first digit gives the part of the arc -/
lemma S_mem (h0 : ¬∀ i, a i = 0) (h1 : ∃ i, a i = 0) (h1' : ∃ i, sh a 1 i = 0)
    (h0' : ¬∀ i, sh a 1 i = 0) :
    (a 0 = 0 → S n A B a ∈ Ioo t (t + (t' - t) / 2 ^ n)) ∧
      (a 0 ≠ 0 → S n A B a ∈ Ioo (t' - (t' - t) / 2 ^ n) t') :=
  by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have st := S_step (A := A) (B := B) E.hn a
  have g1 := S_lt E h1'; have g0 := S_gt E h0'
  have eA := E.A_eq; have eB := E.B_eq
  refine
    ⟨fun h2 => ⟨S_gt E h0, lt_of_mul_lt_mul_left ?_ p.le⟩, fun h2 =>
      ⟨lt_of_mul_lt_mul_left ?_ p.le, S_lt E h1⟩⟩
  · rw [dv, ite_eq_left h2, eA] at st
    rw [st, mul_add, mul_div_cancel₀ _ p.ne']; linarith
  · rw [dv, ite_eq_right h2, eB] at st
    rw [st, mul_sub, mul_div_cancel₀ _ p.ne']; linarith

lemma S_lt_of {i : ℕ} :
    ∀ {a b : ℕ → ℕ},
      (∀ j < i, a j = b j) →
        a i = 0 → b i ≠ 0 → (∃ j, sh a (i + 1) j = 0) → S n A B a < S n A B b :=
  by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have p1 : (1 : ℝ) ≤ 2 ^ n - 1 :=
    by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two E.hn
    linarith
  induction i with
  | zero =>
    intro a b _ h1 h2 h3
    refine lt_of_mul_lt_mul_left ?_ p.le
    have g1 := S_lt E h3; have g2 := S_ge E (sh b 1)
    rw [S_step E.hn, S_step E.hn, dv, dv, ite_eq_left h1, ite_eq_right h2, E.A_eq, E.B_eq]
    have := E.lt
    rw [zero_add] at g1
    nlinarith
  | succ i ih =>
    intro a b h h1 h2 h3
    refine lt_of_mul_lt_mul_left ?_ p.le
    rw [S_step E.hn, S_step E.hn, h 0 (by omega)]
    refine
      add_lt_add_right
        (ih (fun j hj => by simp only [sh]; exact h _ (by omega))
          (by simpa [sh, add_comm] using h1) (by simpa [sh, add_comm] using h2) ?_)
        _
    rw [sh_sh, show 1 + (i + 1) = i + 1 + 1 by ring]; exact h3

/-- **The tuned angle is strictly monotone.** -/
theorem S_mono (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (ha1 : ∀ N, ∃ j, sh a N j = 0) (hb1 : ∀ N, ∃ j, sh b N j = 0)
    (h : S 1 0 1 a < S 1 0 1 b) : S n A B a < S n A B b := by
  classical
  have hne : ∃ i, a i ≠ b i := by by_contra! h1; rw [funext h1] at h; exact lt_irrefl _ h
  have h1 := Nat.find_spec hne
  have h2 : ∀ j < Nat.find hne, a j = b j := fun j hj => not_not.1 (Nat.find_min hne hj)
  rcases ha (Nat.find hne) with h3 | h3 <;> rcases hb (Nat.find hne) with h4 | h4
  · exact absurd (h3.trans h4.symm) h1
  · exact S_lt_of E h2 h3 (by omega) (ha1 _)
  · exact
      absurd (S_lt_of ends01 (fun j hj => (h2 j hj).symm) h4 (by omega) (hb1 _)) h.not_gt
  · exact absurd (h3.trans h4.symm) h1

end

/--
**A preperiodic sequence of digits**, periodic from `M` on with period `m`, with both digits in
the period
-/
structure Pre (a : ℕ → ℕ) (M m : ℕ) : Prop where
  bit : ∀ i, a i = 0 ∨ a i = 1
  dg : Dg (sh a M) m
  n0 : ¬∀ i, sh a M i = 0
  n1 : ¬∀ i, sh a M i = 1

lemma Pre.of (h : Dg a m) (h0 : ¬∀ i, a i = 0) (h1 : ¬∀ i, a i = 1) : Pre a 0 m :=
  ⟨h.bit, by rwa [sh_zero], by rwa [sh_zero], by rwa [sh_zero]⟩

/-- every tail has both digits -/
lemma Pre.tail (h : Pre a M m) (N : ℕ) : (∃ j, sh a N j = 0) ∧ ¬ ∀ j, sh a N j = 0 := by
  have h1 : ∀ j, sh (sh a M) N j = sh a N (M + j) := fun j => by simp only [sh]; congr 1; omega
  constructor
  · by_contra! h2
    refine sh_not h.dg h.n1 N fun j => ?_
    rw [h1]; exact (h.bit _).resolve_left (h2 _)
  · exact fun h2 => sh_not h.dg h.n0 N fun j => by rw [h1]; exact h2 _

lemma Pre.sh (h : Pre a M m) (N : ℕ) : Pre (sh a N) M m :=
  ⟨fun i => h.bit _,
    by
    have h1 : TnI.sh (TnI.sh a N) M = TnI.sh (TnI.sh a M) N := by
      rw [sh_sh, sh_sh, add_comm]
    rw [h1]; exact h.dg.sh N, fun h2 =>
    (h.tail (N + M)).2 fun j => by rw [← sh_sh]; exact h2 j, fun h2 =>
    by
    obtain ⟨j, hj⟩ := (h.tail (N + M)).1
    rw [← sh_sh, h2 j] at hj; exact one_ne_zero hj⟩

lemma Pre.mono {b : ℕ → ℕ} {M' m' : ℕ} (E : Ends n A B t t') (ha : Pre a M m)
    (hb : Pre b M' m') (h : S 1 0 1 a < S 1 0 1 b) : S n A B a < S n A B b :=
  S_mono E ha.bit hb.bit (fun N => (ha.tail N).1) (fun N => (hb.tail N).1) h

lemma Pre.ioo (E : Ends n A B t t') (h : Pre a M m) :
    (a 0 = 0 → S n A B a ∈ Ioo t (t + (t' - t) / 2 ^ n)) ∧
      (a 0 ≠ 0 → S n A B a ∈ Ioo (t' - (t' - t) / 2 ^ n) t') :=
  by
  have h0 := h.tail 0; rw [sh_zero] at h0
  exact S_mem E h0.2 h0.1 (h.tail 1).1 (h.tail 1).2

/-- the binary digits -/
def bd (φ : ℝ) (i : ℕ) : ℕ := if Int.fract (2 ^ i * φ) < 1 / 2 then 0 else 1

lemma fract_mul (k : ℕ) (x : ℝ) : Int.fract (2 ^ k * Int.fract x) = Int.fract (2 ^ k * x) := by
  refine Int.fract_eq_fract.2 ⟨-(2 ^ k * ⌊x⌋), ?_⟩
  rw [Int.fract]; push_cast; ring

lemma bd_sh (φ : ℝ) (i : ℕ) : sh (bd φ) i = bd (Int.fract (2 ^ i * φ)) := funext fun j => by
  simp only [sh, bd, fract_mul]; rw [← mul_assoc, ← pow_add, add_comm j i]

lemma bd_sum {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) : S 1 0 1 (bd φ) = φ :=
  by
  have key : ∀ k : ℕ, ∀ φ : ℝ, 0 ≤ φ → φ < 1 → |S 1 0 1 (bd φ) - φ| ≤ 1 / 2 ^ k := fun k =>
    by
    induction k with
    | zero =>
      intro φ h0 h1
      have g1 := S_ge ends01 (bd φ); have g2 := S_le ends01 (bd φ)
      rw [pow_zero, div_one, abs_le]; constructor <;> linarith
    | succ k ih =>
      intro φ h0 h1
      have h2 := ih _ (Int.fract_nonneg (2 ^ 1 * φ)) (Int.fract_lt_one _)
      have h3 := S_step (A := 0) (B := 1) one_pos (bd φ)
      rw [bd_sh] at h3
      have h4 : 2 * φ = dv 0 1 (bd φ 0) + Int.fract (2 ^ 1 * φ) :=
        by
        have e0 : bd φ 0 = if φ < 1 / 2 then 0 else 1 := by
          simp only [bd, pow_zero, one_mul, Int.fract_eq_self.2 ⟨h0, h1⟩]
        rw [e0]; split_ifs with h5
        · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]; simp [dv]
        · rw [show Int.fract (2 ^ 1 * φ) = 2 * φ - 1 by rw [Int.fract_eq_iff]; exact ⟨by linarith,
            by linarith, 1, by push_cast; ring⟩];
          simp [dv]
      have h5 :
        2 * (S 1 0 1 (bd φ) - φ) =
          S 1 0 1 (bd (Int.fract (2 ^ 1 * φ))) - Int.fract (2 ^ 1 * φ) :=
        by simp only [pow_one] at h2 h3 h4 ⊢; linarith
      rw [← h5, abs_mul, abs_two] at h2
      rw [pow_succ, ← div_div]; linarith
  have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / 2 ^ k) atTop (𝓝 0) := by
    simpa [one_div] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h3 := ge_of_tendsto' h2 fun k => key k φ h0 h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)

/-- **Digits of a rational angle.** -/
theorem exists_pre {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) (hm : 0 < m)
    (hper : ∃ k : ℤ, 2 ^ (M + m) * φ = 2 ^ M * φ + k) (hne : ∀ k : ℤ, 2 ^ M * φ ≠ k) :
    ∃ a, Pre a M m ∧ φ = S 1 0 1 a :=
  by
  have hb : ∀ i, bd φ i = 0 ∨ bd φ i = 1 := fun i => by unfold bd; split_ifs <;> simp
  have e := bd_sh φ M
  have e1 := bd_sum (Int.fract_nonneg (2 ^ M * φ)) (Int.fract_lt_one _)
  rw [← e] at e1
  refine
    ⟨bd φ, ⟨hb, ⟨hm, fun i => hb _, fun i => ?_⟩, fun h => ?_, fun h => ?_⟩,
      (bd_sum h0 h1).symm⟩
  · obtain ⟨k, hk⟩ := hper
    simp only [sh, bd]
    have h2 : Int.fract ((2 : ℝ) ^ (M + (i + m)) * φ) = Int.fract (2 ^ (M + i) * φ) :=
      Int.fract_eq_fract.2
        ⟨2 ^ i * k, by
          rw [show M + (i + m) = i + (M + m) by ring, pow_add, mul_assoc, hk, pow_add];
          push_cast; ring⟩
    rw [h2]
  · rw [funext h, S0 ends01] at e1
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 e1.symm
    exact hne k hk.symm
  · rw [funext h, S1 ends01] at e1
    exact (Int.fract_lt_one (2 ^ M * φ)).ne e1.symm

end MLC.Tr
