/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Digits

/-!
# Rotation coordinates for the Fibonacci word

The reciprocal golden ratio controls how an extra digit changes the coordinate.
The inverse of a cut determines a digit that separates its two sides.
-/

@[expose] public section

noncomputable section
namespace FibShift
open Real Nat

/-- The reciprocal of the golden ratio. -/
def B : ℝ := -goldenConj

lemma bp : 0 < B := neg_pos.mpr goldenConj_neg

lemma bu : B < 1 := by unfold B; linarith [neg_one_lt_goldenConj]

lemma bs : B * B = 1 - B := by unfold B; linarith [goldenConj_sq]

lemma b2 : 1 < B + B := by nlinarith [bs, bp, bu]

lemma irr (n : ℕ) (hn : n ≠ 0) : Irrational ((n : ℝ) * B) :=
  goldenConj_irrational.neg.natCast_mul hn

/-- The map sending a positive cut index to a smaller index. -/
def T (n : ℕ) := ⌊(n : ℝ) * B⌋₊

lemma tl (n : ℕ) : (T n : ℝ) ≤ n * B := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) bp.le)

lemma tu (n : ℕ) : (n : ℝ) * B < T n + 1 := Nat.lt_floor_add_one _

lemma tstrict (n : ℕ) (h : n ≠ 0) : (T n : ℝ) < n * B :=
  lt_of_le_of_ne (tl n) ((irr n h).ne_nat _).symm

lemma drop (n : ℕ) (h : n ≠ 0) : T n < n := by
  have : (T n : ℝ) < n :=
    (tl n).trans_lt (mul_lt_of_lt_one_right (by exact_mod_cast Nat.pos_of_ne_zero h) bu)
  exact_mod_cast this

lemma floor_of (n a : ℕ) (h : (a : ℝ) ≤ n * B) (k : (n : ℝ) * B < a + 1) : T n = a :=
  (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) bp.le)).mpr ⟨h, k⟩

lemma tz : T 0 = 0 := by simp [T]

lemma tone : T 1 = 0 := by have := drop 1 (by decide); omega

/-- The fractional part of the rotation at index n + 1. -/
def cut (n : ℕ) : ℝ := (n + 1 : ℝ) * B - T (n + 1)

/-- The reflected coordinate for an input of value n. -/
def x (n : ℕ) : ℝ := 1 - cut n

lemma rangeC (n : ℕ) : 0 < cut n ∧ cut n < 1 := by
  have l := tstrict (n + 1) (by omega)
  have u := tu (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at l u
  unfold cut; constructor <;> linarith

lemma rangeX (n : ℕ) : 0 < x n ∧ x n < 1 := by
  unfold x; constructor <;> linarith [(rangeC n).1, (rangeC n).2]

lemma base : cut 0 = B := by simp [cut, tone]

lemma avoid (i j : ℕ) : x i ≠ cut j := by
  intro e
  have h := (irr (i + 1 + (j + 1)) (by omega)).ne_nat (1 + T (i + 1) + T (j + 1))
  apply h; push_cast; unfold x cut at e; linarith

/-- An expression for the coordinate in terms of the two weighted sums. -/
def raw (w : Word) : ℝ := (raise w : ℝ) + 1 - value w - (value w + 1 : ℝ) * B

lemma rawStep (b : Bool) (w : Word) :
    raw (b :: w) = B * (1 - raw w) + digit b * (1 - B) := by
  unfold raw; rw [vc, rc]; push_cast
  linarith only [congrArg (fun z : ℝ => ((value w : ℝ) + 1) * z) bs]

lemma rangeR (w : Word) (h : OK w) :
    0 < raw w ∧ raw w < 1 ∧ (last w = false → raw w < B) ∧ (last w = true → B < raw w) := by
  induction w with
  | nil =>
    simp only [raw, raise, value, ev, last, Nat.cast_zero]
    simp only [zero_add, sub_zero, Bool.false_eq_true, false_implies, true_implies, and_true]
    exact ⟨by linarith [bu], by linarith [bp], by linarith [b2]⟩
  | cons b w ih =>
    obtain ⟨l, u, t, _⟩ := ih h.1
    have lo := mul_pos bp (sub_pos.mpr u)
    have up := mul_pos bp l
    rw [rawStep]
    cases b
    · simp only [digit, last, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul,
        add_zero, true_implies, false_implies, and_true]; exact ⟨lo, by linarith [bu], by linarith⟩
    · have H := mul_lt_mul_of_pos_left (t (h.2 rfl)) bp
      simp only [digit, last, Bool.true_eq_false, ↓reduceIte, Nat.cast_one, one_mul,
        false_implies, true_implies, true_and]
      exact ⟨by linarith [bu], by linarith, by linarith [bs]⟩

lemma coord {w : Word} (h : OK w) : x (value w) = raw w := by
  have q := rangeR w h
  unfold x cut
  obtain ⟨l, u, _⟩ := q
  unfold raw at *
  have lo := tl (value w + 1); have hi := tu (value w + 1)
  rw [Nat.cast_add, Nat.cast_one] at lo hi
  have eq : raise w = T (value w + 1) + value w := by
    have a : (raise w : ℝ) < T (value w + 1) + (value w : ℝ) + 1 := by linarith
    have b : (T (value w + 1) : ℝ) + value w < (raise w : ℝ) + 1 := by linarith
    have e : raise w < T (value w + 1) + value w + 1 := by exact_mod_cast a
    have f : T (value w + 1) + value w < raise w + 1 := by exact_mod_cast b
    omega
  rw [eq]; push_cast; ring

lemma anyValue (n : ℕ) : ∃ w, OK w ∧ value w = n := by
  obtain ⟨w, h, _, e⟩ :=
    repr (greatestFib n) n ((lt_fib_greatestFib_add_one n).trans_le (fib_mono (by omega)))
  exact ⟨w, h, e⟩

lemma bit_iff (n : ℕ) : bit n ↔ B < x n := by
  constructor
  · rintro ⟨w, h, rfl, t⟩; rw [coord h]; exact (rangeR w h).2.2.2 t
  · intro e
    obtain ⟨w, h, rfl⟩ := anyValue n
    rw [coord h] at e
    exact ⟨w, h, rfl, by
      cases t : last w
      · exact (not_lt_of_ge e.le ((rangeR w h).2.2.1 t)).elim
      · rfl⟩

lemma floor_same (u v : ℕ) (a b : ℝ) (h : a + u = b + v)
    (p : 0 < a) (q : a < 1) (r : 0 < b) (s : b < 1) : a = b := by
  have h1 : u < v + 1 := by exact_mod_cast (show (u : ℝ) < v + 1 by linarith)
  have h2 : v < u + 1 := by exact_mod_cast (show (v : ℝ) < u + 1 by linarith)
  have e : u = v := by omega
  rw [e] at h; linarith

lemma inj : Function.Injective cut := by
  suffices H : ∀ i j, i < j → cut i ≠ cut j by
    intro i j h; rcases lt_trichotomy i j with u | u | u
    · exact (H i j u h).elim
    · exact u
    · exact (H j i u h.symm).elim
  intro i j l e
  apply (irr (j - i) (by omega)).ne_int ((T (j + 1) : ℤ) - T (i + 1))
  rw [Nat.cast_sub l.le]; push_cast; unfold cut at e; linarith

lemma gap (m : ℕ) : cut (m + 1) = cut m + B ∨ cut (m + 1) = cut m + B - 1 := by
  have p := rangeC (m + 1)
  have q := rangeC m
  have u : T (m + 1) ≤ T (m + 1 + 1) := by
    by_contra! h
    have t : ((T (m + 1 + 1)) : ℝ) + 1 ≤ T (m + 1) := by exact_mod_cast h
    unfold cut at p q; push_cast at p; linarith [bp]
  have v : T (m + 1 + 1) ≤ T (m + 1) + 1 := by
    by_contra! h
    have t : ((T (m + 1)) : ℝ) + 1 + 1 ≤ T (m + 1 + 1) := by exact_mod_cast h
    unfold cut at p q; push_cast at p; linarith [bu]
  rcases show T (m + 1 + 1) = T (m + 1) ∨ T (m + 1 + 1) = T (m + 1) + 1 by omega with e | e
  · left; unfold cut; rw [e]; push_cast; ring
  · right; unfold cut; rw [e]; push_cast; ring

/-- The affine map for reading one further digit. -/
def H (b : Bool) (y : ℝ) := B * (1 - y) + digit b * (1 - B)

lemma H0 (y : ℝ) : H false y = B * (1 - y) := by simp [H, digit]

lemma H1 (y : ℝ) : H true y = 1 - B * y := by simp [H, digit]; ring

lemma child {w : Word} {b : Bool} (h : OK (b :: w)) :
    x (value (b :: w)) = H b (x (value w)) := by rw [coord h, coord h.1, rawStep]; rfl

lemma inverse (m : ℕ) (h : 0 < m) :
    ∃ b, (b = true → cut (T m) < B) ∧ cut m = H b (cut (T m)) := by
  obtain ⟨l, u⟩ := rangeC m
  have p := rangeC (T m)
  have E : T (m + 1) = T m ∨ T (m + 1) = T m + 1 := by
    obtain _ | i := m
    · omega
    have e := gap i
    unfold cut at e
    push_cast at e
    rcases e with e | e
    · left; exact_mod_cast (show (T (i + 1 + 1) : ℝ) = T (i + 1) by linarith)
    · right; exact_mod_cast (show (T (i + 1 + 1) : ℝ) = T (i + 1) + 1 by linarith)
  rcases E with e | e
  · have y : B < cut m := by unfold cut; rw [e]; linarith [tstrict m h.ne']
    let z := ((T m : ℝ) + 1) * B + T m - m
    have eq : B * z = 1 - cut m := by
      unfold cut z; rw [e]; linarith only [congrArg (fun a : ℝ => ((T m : ℝ) + 1) * a) bs]
    have lz : 0 < z := pos_of_mul_pos_right (by linarith : 0 < B * z) bp.le
    have uz : z < B := lt_of_mul_lt_mul_left (by linarith [bs] : B * z < B * B) bp.le
    have f : cut (T m) = z := by
      apply floor_same (T (T m + 1) + T m) m _ _ _ p.1 p.2 lz (uz.trans bu)
      unfold cut z; push_cast; ring
    exact ⟨true, fun _ => f.symm ▸ uz, by rw [H1, f]; linarith⟩
  · have y : cut m < B := by unfold cut; rw [e]; push_cast; linarith [tu m]
    let z := ((T m : ℝ) + 1) * B + T m + 1 - m
    have eq : B * z = B - cut m := by
      unfold cut z; rw [e]; push_cast; linarith only
        [congrArg (fun a : ℝ => ((T m : ℝ) + 1) * a) bs]
    have lz : 0 < z := pos_of_mul_pos_right (by linarith : 0 < B * z) bp.le
    have uz : z < 1 := lt_of_mul_lt_mul_left (by linarith : B * z < B * 1) bp.le
    have f : cut (T m) = z := by
      apply floor_same (T (T m + 1) + T m + 1) m _ _ _ p.1 p.2 lz uz
      unfold cut z; push_cast; ring
    exact ⟨false, by simp, by rw [H0, f]; linarith⟩

end FibShift
