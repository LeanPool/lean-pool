/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrG
public import LeanPool.MandelbrotLocalConnectivity.WakeDC

/-! # The sides of the diameter, and the pair `s, s'`

notes-review/Fibers-proof.md, Section 7, the end of Lemma 7. `Side a m θ`: a translate of `θ` is
in the half circle `((a + m)/2, (a + m + 1)/2)`; only the parity of `m` matters.
If the orbits of `s`, `s'` are as in `Orbs`, and `2^i t`, `2^i t'` are on one side for all `i`,
then `2^i s`, `2^i s'` are on one side for all `i` (`sides`), and `(s, s')` is a pair in the sense
of `WakeD.Pair` (`pair`).
-/

@[expose] public section

open Set Filter Topology

noncomputable section
namespace MLC.Fbr
open MLC.WakeD (Pair)

variable {n p : ℕ} {t t' a s s' x y θ θ' θ'' u v : ℝ} {b : Bool} {m m' : ℤ} {S : ℝ → ℝ → Prop}

/-- a translate of `θ` is in the half circle number `m` -/
def Side (a : ℝ) (m : ℤ) (θ : ℝ) : Prop := ∃ k : ℤ, a + m < 2 * (θ + k) ∧ 2 * (θ + k) < a + m + 1

/-- the two angles are on the same side of the diameter `a/2, (a+1)/2` -/
def SameSide (a θ θ' : ℝ) : Prop := ∃ m : ℤ, Side a m θ ∧ Side a m θ'

lemma Side.shift (h : Side a m θ) (j : ℤ) : Side a (m + 2 * j) θ := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k + j, by push_cast; linarith, by push_cast; linarith⟩

lemma Side.uniq (h : Side a m θ) (h' : Side a m' θ) : ∃ j : ℤ, m' = m + 2 * j := by
  obtain ⟨k, h1, h2⟩ := h; obtain ⟨k', h3, h4⟩ := h'
  refine ⟨k' - k, ?_⟩
  have e1 : (m' : ℝ) < m + 2 * (k' - k) + 1 := by linarith
  have e2 : (m : ℝ) + 2 * (k' - k) < m' + 1 := by linarith
  have e1 : m' < m + 2 * (k' - k) + 1 := by exact_mod_cast e1
  have e2 : m + 2 * (k' - k) < m' + 1 := by exact_mod_cast e2
  omega

lemma Side.add (h : Side a m θ) (j : ℤ) : Side a m (θ + j) := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k - j, by push_cast; linarith, by push_cast; linarith⟩

lemma SameSide.symm (h : SameSide a θ θ') : SameSide a θ' θ := h.imp fun _ h => h.symm

lemma SameSide.trans (h : SameSide a θ θ') (h' : SameSide a θ' θ'') : SameSide a θ θ'' := by
  obtain ⟨m, h1, h2⟩ := h; obtain ⟨m', h3, h4⟩ := h'
  obtain ⟨j, rfl⟩ := h2.uniq h3
  exact ⟨_, h1.shift j, h4⟩

lemma SameSide.add (h : SameSide a θ θ') (i j : ℤ) : SameSide a (θ + i) (θ' + j) :=
  h.imp fun _ h => ⟨h.1.add i, h.2.add j⟩

/-- an interval without an end of the diameter is on one side -/
lemma same_of (h : u ≤ v) (hn : ∀ y ∈ Icc u v, ∀ m : ℤ, 2 * y ≠ a + m) : SameSide a u v :=
  by
  have h1 := Int.floor_le (2 * u - a); have h2 := Int.lt_floor_add_one (2 * u - a)
  set m := ⌊2 * u - a⌋
  have h3 : a + m < 2 * u := lt_of_le_of_ne (by linarith) fun e => hn u ⟨le_rfl, h⟩ m e.symm
  have h4 : 2 * v < a + m + 1 := by
    by_contra! h5
    exact hn ((a + m + 1) / 2) ⟨by linarith, by linarith⟩ (m + 1) (by push_cast; ring)
  exact
    ⟨m, ⟨0, by push_cast; linarith, by push_cast; linarith⟩,
      ⟨0, by push_cast; linarith, by push_cast; linarith⟩⟩

/-- the angles of a portrait, arithmetic part -/
structure Pt (n : ℕ) (t t' : ℝ) : Prop where
  two : 2 ≤ n
  P : Pair n t t'
  ex : ∀ k : ℕ, 0 < k → k < n → ∀ m : ℤ, (2 : ℝ) ^ k * t ≠ t + m
  ex' : ∀ k : ℕ, 0 < k → k < n → ∀ m : ℤ, (2 : ℝ) ^ k * t' ≠ t' + m

/-- the end of the arc number `b` that is also an end of `[t, t']` -/
def en (t t' : ℝ) (b : Bool) : ℝ := if b then t' else t

namespace Pt
variable (A : Pt n t t')
include A

lemma ar : Ar n t t' := ⟨A.two, A.P.lt⟩

/-- **The arcs `2^i I₀`, `0 < i < n`, do not meet `(t, t')`.** -/
theorem off0 {i : ℕ} (h0 : 0 < i) (hi : i < n) (hy : y ∈ Icc t (t + (t' - t) / 2 ^ n))
    (m : ℤ) : 2 ^ i * y + m ∉ Ioo t t' := fun h =>
  by
  obtain ⟨m₁, hm⟩ := A.P.per
  have hB : (0 : ℝ) < 2 ^ i := by positivity
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (n - i) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hBK : K * 2 ^ i = 2 ^ n := by rw [hK, ← pow_add]; congr 1; omega
  have h1 : (2 : ℝ) ^ i * t ≤ 2 ^ i * y := mul_le_mul_of_nonneg_left hy.1 hB.le
  have h2 : 2 ^ i * t + m ≤ t := by by_contra! h3; exact A.P.no i m ⟨h3, by linarith [h.2]⟩
  have h3 : 2 ^ n * (y - t) ≤ t' - t := by rw [mul_comm, ← le_div_iff₀ hN]; linarith [hy.2]
  have h4 := mul_le_mul_of_nonneg_left h2 hK0.le
  have h5 := mul_lt_mul_of_pos_left h.1 hK0
  have e4 : K * (2 ^ i * t + m) = t + m₁ + K * m := by rw [mul_add, ← mul_assoc, hBK, hm]
  have e5 : K * (2 ^ i * y + m) = t + m₁ + 2 ^ n * (y - t) + K * m := by
    rw [mul_add, ← mul_assoc, hBK]; linear_combination hm
  rw [e4] at h4; rw [e5] at h5
  have e6 :
    (2 : ℝ) ^ (n - i) * t + ((-m₁ - 2 ^ (n - i) * m : ℤ) : ℝ) = K * t - m₁ - K * m := by
    push_cast; rw [← hK]; ring
  have h6 := A.P.no (n - i) (-m₁ - 2 ^ (n - i) * m)
  rw [e6] at h6
  rcases (show t ≤ K * t - m₁ - K * m by linarith).eq_or_lt with h7 | h7
  · exact
      A.ex (n - i) (by omega) (by omega) (m₁ + 2 ^ (n - i) * m)
        (by push_cast; rw [← hK]; linarith)
  · exact h6 ⟨h7, by linarith⟩

/-- **The arcs `2^i I₁`, `0 < i < n`, do not meet `(t, t')`.** -/
theorem off1 {i : ℕ} (h0 : 0 < i) (hi : i < n) (hy : y ∈ Icc (t' - (t' - t) / 2 ^ n) t')
    (m : ℤ) : 2 ^ i * y + m ∉ Ioo t t' := fun h =>
  by
  obtain ⟨m₁, hm⟩ := A.P.per'
  have hB : (0 : ℝ) < 2 ^ i := by positivity
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (n - i) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hBK : K * 2 ^ i = 2 ^ n := by rw [hK, ← pow_add]; congr 1; omega
  have h1 : (2 : ℝ) ^ i * y ≤ 2 ^ i * t' := mul_le_mul_of_nonneg_left hy.2 hB.le
  have h2 : t' ≤ 2 ^ i * t' + m := by
    by_contra! h3; exact A.P.no' i m ⟨by linarith [h.1], h3⟩
  have h3 : 2 ^ n * (t' - y) ≤ t' - t := by rw [mul_comm, ← le_div_iff₀ hN]; linarith [hy.1]
  have h4 := mul_le_mul_of_nonneg_left h2 hK0.le
  have h5 := mul_lt_mul_of_pos_left h.2 hK0
  have e4 : K * (2 ^ i * t' + m) = t' + m₁ + K * m := by rw [mul_add, ← mul_assoc, hBK, hm]
  have e5 : K * (2 ^ i * y + m) = t' + m₁ - 2 ^ n * (t' - y) + K * m := by
    rw [mul_add, ← mul_assoc, hBK]; linear_combination hm
  rw [e4] at h4; rw [e5] at h5
  have e6 :
    (2 : ℝ) ^ (n - i) * t' + ((-m₁ - 2 ^ (n - i) * m : ℤ) : ℝ) = K * t' - m₁ - K * m := by
    push_cast; rw [← hK]; ring
  have h6 := A.P.no' (n - i) (-m₁ - 2 ^ (n - i) * m)
  rw [e6] at h6
  rcases (show K * t' - m₁ - K * m ≤ t' by linarith).eq_or_lt with h7 | h7
  · exact
      A.ex' (n - i) (by omega) (by omega) (m₁ + 2 ^ (n - i) * m)
        (by push_cast; rw [← hK]; linarith)
  · exact h6 ⟨by linarith, h7⟩

lemma off (hx : x ∈ Ioo t t') (b : Bool) {i : ℕ} (h0 : 0 < i) (hi : i < n) (m : ℤ) :
    2 ^ i * br n t t' b x + m ∉ Ioo t t' :=
  by
  cases b
  · exact A.off0 h0 hi (Ioo_subset_Icc_self (Ar.ff' (n := n) hx)) m
  · exact A.off1 h0 hi (Ioo_subset_Icc_self (Ar.tt' (n := n) hx)) m

/-- between `br b x` and the end `en b` nothing is on the diameter after `r < n - 1` steps
-/
lemma same_en (ha : a ∈ Ioo t t') (hx : x ∈ Ioo t t') (b : Bool) {r : ℕ} (hr : r + 1 < n) :
    SameSide a (2 ^ r * br n t t' b x) (2 ^ r * en t t' b) :=
  by
  have hB : (0 : ℝ) < 2 ^ r := by positivity
  have key :
    ∀ (y : ℝ) (m : ℤ),
      (∀ m : ℤ, 2 ^ (r + 1) * (y / 2 ^ r) + m ∉ Ioo t t') → 2 * y ≠ a + m :=
    fun y m h e =>
    h (-m)
      (by
        have : (2 : ℝ) ^ (r + 1) * (y / 2 ^ r) = 2 * y := by rw [pow_succ]; field_simp
        rw [this, e]; push_cast; rwa [add_neg_cancel_right])
  cases b
  · have h1 := Ar.ff' (n := n) hx
    refine
      (same_of (u := 2 ^ r * t) (mul_le_mul_of_nonneg_left h1.1.le hB.le) fun y hy m =>
          key y m (A.off0 (Nat.succ_pos r) hr ⟨?_, ?_⟩)).symm
    · rw [le_div_iff₀ hB, mul_comm]; exact hy.1
    · rw [div_le_iff₀ hB, mul_comm];
      exact hy.2.trans (mul_le_mul_of_nonneg_left h1.2.le hB.le)
  · have h1 := Ar.tt' (n := n) hx
    refine
      same_of (v := 2 ^ r * t') (mul_le_mul_of_nonneg_left h1.2.le hB.le) fun y hy m =>
        key y m (A.off1 (Nat.succ_pos r) hr ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hB, mul_comm];
      exact (mul_le_mul_of_nonneg_left h1.1.le hB.le).trans hy.1
    · rw [div_le_iff₀ hB, mul_comm]; exact hy.2

/-- the two branches as maps `x ↦ x + integer`; the integers have different parity -/
lemma ints :
    ∃ k : Bool → ℤ,
      (∀ b x, 2 ^ n * br n t t' b x = x + k b) ∧ ∀ j : ℤ, k true - k false ≠ 2 * j :=
  by
  obtain ⟨m, hm⟩ := A.P.per; obtain ⟨m', hm'⟩ := A.P.per'
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine ⟨fun b => if b then m' else m, fun b x => ?_, fun j e => ?_⟩
  · cases b
    · simp only [br_false]; rw [mul_add, mul_div_cancel₀ _ h2, hm]; simp; ring
    · simp only [br_true]; rw [mul_sub, mul_div_cancel₀ _ h2, hm']; simp; ring
  · have e : m' - m = 2 * j := by simpa using e
    have e : (m' : ℝ) - m = 2 * j := by exact_mod_cast e
    have h3 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; have := A.P.hn; omega
    rw [h3] at hm hm'
    exact A.P.half j (by linarith)

/-- after `n - 1` steps -/
lemma same_last (ha : a ∈ Ioo t t') (hx : x ∈ Ioo t t') (hy : y ∈ Ioo t t') (h1 : x ≠ a)
    (h2 : y ≠ a) {b b' : Bool} (h : b = b' ↔ (x < a ↔ y < a)) :
    SameSide a (2 ^ (n - 1) * br n t t' b x) (2 ^ (n - 1) * br n t t' b' y) :=
  by
  obtain ⟨k, hk, hodd⟩ := A.ints
  have h01 : t' < t + 1 := by linarith [A.P.pos, A.P.lt_one]
  have h3 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; have := A.P.hn; omega
  have lo :
    ∀ {z : ℝ} (b : Bool),
      z ∈ Ioo t t' → z < a → Side a (k b - 1) (2 ^ (n - 1) * br n t t' b z) :=
    fun {z} b hz hza => by
    have h4 := hk b z; rw [h3, mul_assoc] at h4
    exact ⟨0, by push_cast; linarith [hz.1, ha.2], by push_cast; linarith⟩
  have hi :
    ∀ {z : ℝ} (b : Bool),
      z ∈ Ioo t t' → a < z → Side a (k b) (2 ^ (n - 1) * br n t t' b z) :=
    fun {z} b hz hza => by
    have h4 := hk b z; rw [h3, mul_assoc] at h4
    exact ⟨0, by push_cast; linarith, by push_cast; linarith [hz.2, ha.1]⟩
  have par : ∀ {b b' : Bool}, b ≠ b' → ∃ j : ℤ, k b' = k b - 1 + 2 * j := fun {b b'} hb =>
    by
    rcases Int.even_or_odd' (k b' - k b) with ⟨j, hj | hj⟩
    · exfalso
      cases b <;> cases b'
      · exact hb rfl
      · exact hodd j hj
      · exact hodd (-j) (by linarith)
      · exact hb rfl
    · exact ⟨j + 1, by linarith⟩
  rcases lt_or_gt_of_ne h1 with h4 | h4 <;> rcases lt_or_gt_of_ne h2 with h5 | h5
  · obtain rfl := h.2 (iff_of_true h4 h5)
    exact ⟨_, lo b hx h4, lo b hy h5⟩
  · obtain ⟨j, hj⟩ :=
      par (b := b) (b' := b') fun e => absurd ((h.1 e).1 h4) (not_lt.2 h5.le)
    exact ⟨k b', by rw [hj]; exact (lo b hx h4).shift j, hi b' hy h5⟩
  · obtain ⟨j, hj⟩ :=
      par (b := b') (b' := b) fun e => absurd ((h.1 e.symm).2 h5) (not_lt.2 h4.le)
    exact ⟨k b, hi b hx h4, by rw [hj]; exact (lo b' hy h5).shift j⟩
  · obtain rfl := h.2 (iff_of_false (not_lt.2 h4.le) (not_lt.2 h5.le))
    exact ⟨_, hi b hx h4, hi b hy h5⟩

/-- the points `2^(n j) s`, `2^(n j) s'` modulo `1` -/
lemma orb (O : Orbs n t t' a s s' S) (j : ℕ) :
    ∃ X X', S X X' ∧ ∃ m m' : ℤ, (2 ^ n) ^ j * s = X + m ∧ (2 ^ n) ^ j * s' = X' + m' :=
  by
  obtain ⟨k, hk, -⟩ := A.ints
  induction j with
  | zero => exact ⟨s, s', O.1, 0, 0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨X, X', hS, m, m', e, e'⟩ := ih
    obtain ⟨-, -, b, b', Z, Z', hZ, rfl, rfl, -⟩ := O.2 X X' hS
    refine ⟨Z, Z', hZ, k b + 2 ^ n * m, k b' + 2 ^ n * m', ?_, ?_⟩
    · rw [pow_succ', mul_assoc, e, mul_add, hk]; push_cast; ring
    · rw [pow_succ', mul_assoc, e', mul_add, hk]; push_cast; ring

omit A in
lemma split (hn : 0 < n) (i : ℕ) (s : ℝ) :
    ∃ j r : ℕ, r < n ∧ (2 : ℝ) ^ i * s = 2 ^ r * ((2 ^ n) ^ j * s) :=
  ⟨i / n, i % n, Nat.mod_lt _ hn, by
    rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]⟩

/-- **`2^i s`, `2^i s'` are on one side of the diameter for all `i`.** -/
theorem sides (ha : a ∈ Ioo t t') (h : ∀ i : ℕ, SameSide a (2 ^ i * t) (2 ^ i * t'))
    (O : Orbs n t t' a s s' S) (i : ℕ) : SameSide a (2 ^ i * s) (2 ^ i * s') :=
  by
  have key :
    ∀ r < n, ∀ j : ℕ, SameSide a (2 ^ r * ((2 ^ n) ^ j * s)) (2 ^ r * ((2 ^ n) ^ j * s')) :=
    fun r hr j => by
    obtain ⟨X, X', hS, m, m', e, e'⟩ := A.orb O j
    obtain ⟨-, -, b, b', Z, Z', hZ, rfl, rfl, z1, z2, hb⟩ := O.2 X X' hS
    obtain ⟨⟨i1, i2⟩, -⟩ := O.2 Z Z' hZ
    have h1 : SameSide a (2 ^ r * br n t t' b Z) (2 ^ r * br n t t' b' Z') :=
      by
      rcases (show r + 1 ≤ n from hr).eq_or_lt with h2 | h2
      · obtain rfl : r = n - 1 := by omega
        exact A.same_last ha i1 i2 z1 z2 hb
      · refine (A.same_en ha i1 b h2).trans (SameSide.trans ?_ (A.same_en ha i2 b' h2).symm)
        have h3 := h r
        obtain ⟨m, h4, h5⟩ := h3
        cases b <;> cases b'
        · exact ⟨m, h4, h4⟩
        · exact ⟨m, h4, h5⟩
        · exact ⟨m, h5, h4⟩
        · exact ⟨m, h5, h5⟩
    have h2 := h1.add (2 ^ r * m) (2 ^ r * m')
    rw [e, e', mul_add, mul_add]; push_cast at h2; exact h2
  obtain ⟨j, r, hr, e⟩ := split A.P.hn i s
  have e' : (2 : ℝ) ^ i * s' = 2 ^ r * ((2 ^ n) ^ j * s') :=
    by
    have h1 : (2 : ℝ) ^ i = 2 ^ r * (2 ^ n) ^ j :=
      by
      have h2 : ∀ (i : ℕ), i = i % n + n * (i / n) := fun i => (Nat.mod_add_div i n).symm
      rcases eq_or_ne s 0 with h0 | h0
      · exact absurd h0 ((A.P.pos.trans ((O.2 _ _ O.1).1.1).1).ne')
      · exact mul_right_cancel₀ h0 (by rw [e]; ring)
    rw [h1]; ring
  rw [e, e']; exact key r hr j

/-- no `2^i s`, `2^i s'` is in `(s, s')` -/
lemma no_mem (O : Orbs n t t' a s s' S) (i : ℕ) (m : ℤ) :
    2 ^ i * s + m ∉ Ioo s s' ∧ 2 ^ i * s' + m ∉ Ioo s s' :=
  by
  obtain ⟨⟨s1, s2⟩, -⟩ := O.2 _ _ O.1
  have p0 := A.P.pos; have p1 := A.P.lt_one
  have key :
    ∀ (r : ℕ) (hr : r < n) (b : Bool) (Z : ℝ) (m : ℤ),
      Z ∈ Ioo t t' →
        br n t t' b Z ∈ Ioo t t' →
          br n t t' b Z ∉ Ioo s s' → 2 ^ r * br n t t' b Z + m ∉ Ioo s s' :=
    fun r hr b Z m hZ h1 h2 h3 =>
    by
    rcases r.eq_zero_or_pos with rfl | h0
    · rw [pow_zero, one_mul] at h3
      have a1 : (-1 : ℝ) < m := by linarith [h3.1, h1.2, s1.1]
      have a2 : (m : ℝ) < 1 := by linarith [h3.2, h1.1, s2.2]
      have a1 : -1 < m := by exact_mod_cast a1
      have a2 : m < 1 := by exact_mod_cast a2
      obtain rfl : m = 0 := by omega
      rw [Int.cast_zero, add_zero] at h3; exact h2 h3
    · exact A.off hZ b h0 hr m ⟨s1.1.trans h3.1, h3.2.trans s2.2⟩
  constructor
  · obtain ⟨j, r, hr, e⟩ := split A.P.hn i s
    obtain ⟨X, X', hS, k, k', e1, e2⟩ := A.orb O j
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, b, b', Z, Z', hZ, rfl, rfl, -⟩ := O.2 X X' hS
    have := key r hr b Z (2 ^ r * k + m) (O.2 Z Z' hZ).1.1 h1 h2
    rw [e, e1]; push_cast at this; rwa [mul_add, add_assoc]
  · obtain ⟨j, r, hr, e⟩ := split A.P.hn i s'
    obtain ⟨X, X', hS, k, k', e1, e2⟩ := A.orb O j
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, b, b', Z, Z', hZ, rfl, rfl, -⟩ := O.2 X X' hS
    have := key r hr b' Z' (2 ^ r * k' + m) (O.2 Z Z' hZ).1.2 h1 h2
    rw [e, e2]; push_cast at this; rwa [mul_add, add_assoc]

/-- a word acts as `2^(n |q|)` modulo `1` -/
lemma wd_pow (q : List Bool) (x : ℝ) :
    ∃ m : ℤ, 2 ^ (n * q.length) * wd n t t' q x = x + m :=
  by
  obtain ⟨k, hk, -⟩ := A.ints
  induction q with
  | nil => exact ⟨0, by simp [wd_nil]⟩
  | cons b q ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 2 ^ (n * q.length) * k b, ?_⟩
    rw [wd_cons, List.length_cons, mul_add, mul_one, pow_add, mul_assoc, hk, mul_add, hm];
    push_cast; ring

/-- **`(s, s')` is a pair.** -/
theorem pair (ha : a ∈ Ioo t t') (h : ∀ i : ℕ, SameSide a (2 ^ i * t) (2 ^ i * t'))
    (O : Orbs n t t' a s s' S) (h1 : s < a) (h2 : a < s') (hp : 0 < p)
    (hs : ∃ m : ℤ, 2 ^ p * s = s + m) (hs' : ∃ m : ℤ, 2 ^ p * s' = s' + m) : Pair p s s' :=
  by
  obtain ⟨⟨s1, s2⟩, -⟩ := O.2 _ _ O.1
  have p0 := A.P.pos; have p1 := A.P.lt_one
  refine
    ⟨hp, p0.trans s1.1, h1.trans h2, s2.2.trans p1, hs, hs', fun i m => (A.no_mem O i m).1,
      fun i m => (A.no_mem O i m).2, fun μ hμ => ?_⟩
  obtain ⟨K, hK⟩ := hs; obtain ⟨K', hK'⟩ := hs'
  have h3 : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h3] at hK hK'
  obtain ⟨m, ⟨k, k1, k2⟩, ⟨k', k3, k4⟩⟩ := A.sides ha h O (p - 1)
  have e : (K' : ℝ) = K + 2 * μ := by linarith
  have a1 : ((K + 2 * k : ℤ) : ℝ) < ((m + 2 : ℤ) : ℝ) := by push_cast; linarith [s1.1, ha.2]
  have a2 : ((m : ℤ) : ℝ) < ((K + 2 * k : ℤ) : ℝ) := by push_cast; linarith
  have a3 : ((K + 2 * μ + 2 * k' : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  have a4 : ((m - 1 : ℤ) : ℝ) < ((K + 2 * μ + 2 * k' : ℤ) : ℝ) := by push_cast; linarith [s2.2,
      ha.1]
  have a1 := Int.cast_lt.1 a1; have a2 := Int.cast_lt.1 a2; have a3 := Int.cast_lt.1 a3;
  have a4 := Int.cast_lt.1 a4
  omega

end Pt
end MLC.Fbr
