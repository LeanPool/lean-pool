/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSF

/-!
# A bijection of finitely many angles that keeps their cyclic order is a rotation

Paper proof: `notes-review/Bdry-proof.md`, section 2.2. `u j = 2^(n j) θ`, `j < q`, are the
angles. The index `K` of an angle counts the angles between `u 0` and it; `MilS.rot_of_index`
numbers the angles in `[0, 1)`.
* **`rot_comb`**: `2^n` moves the angles, numbered in their order in `[0, 1)`, by `a` places, `a`
  prime to `q`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section
namespace MLC.Bd

variable {q n : ℕ} {u : ℕ → ℝ} {θ : ℝ}

/-- the number of angles between `u i` and `y` in the positive direction -/
def rk (q : ℕ) (u : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℕ :=
  ((Finset.range q).filter fun j => Int.fract (u j - u i) < Int.fract (y - u i)).card

/-- reals modulo `1` -/
def Eqv (x y : ℝ) : Prop := ∃ m : ℤ, x = y + m

lemma Eqv.fract {x y : ℝ} (h : Eqv x y) (b : ℝ) : Int.fract (x - b) = Int.fract (y - b) := by
  obtain ⟨m, rfl⟩ := h
  rw [show y + m - b = y - b + (m : ℝ) by ring, Int.fract_add_intCast]

lemma eqv_of_fract {x y b : ℝ} (h : Int.fract (x - b) = Int.fract (y - b)) : Eqv x y := by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h
  exact ⟨m, by linarith⟩

/-- the hypotheses on the angles -/
structure Ang (q : ℕ) (u : ℕ → ℝ) : Prop where
  pos : 0 < q
  per : ∀ j, Eqv (u (j + q)) (u j)
  inj : ∀ i < q, ∀ j < q, Eqv (u i) (u j) → i = j
  ord :
    ∀ i j k,
      Int.fract (u j - u i) < Int.fract (u k - u i) →
        Int.fract (u (j + 1) - u (i + 1)) < Int.fract (u (k + 1) - u (i + 1))
  one : ∀ i j, Eqv (u i) (u j) → Eqv (u (i + 1)) (u (j + 1))

namespace Ang
variable (A : Ang q u)
include A

lemma ord_iff (i j k : ℕ) :
    Int.fract (u j - u i) < Int.fract (u k - u i) ↔
      Int.fract (u (j + 1) - u (i + 1)) < Int.fract (u (k + 1) - u (i + 1)) :=
  by
  refine ⟨A.ord i j k, fun h => ?_⟩
  by_contra! h1
  rcases h1.lt_or_eq with h2 | h2
  · exact lt_asymm h (A.ord i k j h2)
  · exact h.ne ((A.one _ _ (eqv_of_fract h2)).fract _).symm

/-- a sum over the angles does not change if each angle is replaced by the next one -/
lemma card_shift (P : ℝ → Prop) [DecidablePred P] (hP : ∀ x y, Eqv x y → P x → P y) :
    ((Finset.range q).filter fun j => P (u (j + 1))).card =
      ((Finset.range q).filter fun j => P (u j)).card :=
  by
  have hq := A.pos
  have hs : ∀ x y, Eqv x y → Eqv y x := fun x y ⟨m, hm⟩ => ⟨-m, by rw [hm]; push_cast; ring⟩
  have h1 : ∀ j < q, Eqv (u (j + 1)) (u ((j + 1) % q)) := fun j hj =>
    by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
    · have := A.per 0
      rw [show j + 1 = q from h, Nat.mod_self]; simpa using this
    · rw [Nat.mod_eq_of_lt h]; exact ⟨0, by simp⟩
  refine
    Finset.card_bij (fun j _ => (j + 1) % q) (fun j hj => ?_) (fun i hi j hj h => ?_)
      (fun k hk => ?_)
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
    exact
      Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.mod_lt _ hq), hP _ _ (h1 j (Finset.mem_range.1 h2)) h3⟩
  · have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1;
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have h2 : i % q = j % q := Nat.ModEq.add_right_cancel' 1 h
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h2
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hk
    have h2 := Finset.mem_range.1 h2
    have h4 : ((k + (q - 1)) % q + 1) % q = k := by
      rw [Nat.mod_add_mod, show k + (q - 1) + 1 = k + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt h2]
    have h5 := Nat.mod_lt (k + (q - 1)) hq
    refine
      ⟨(k + (q - 1)) % q,
        Finset.mem_filter.2
          ⟨Finset.mem_range.2 h5, hP _ _ (hs _ _ (h1 _ h5)) (by rw [h4]; exact h3)⟩,
        h4⟩

lemma rk_next (i j : ℕ) : rk q u i (u j) = rk q u (i + 1) (u (j + 1)) := by
  classical
  rw [rk, rk, ←
    A.card_shift (fun y => Int.fract (y - u (i + 1)) < Int.fract (u (j + 1) - u (i + 1)))
      fun x y h h' => by rwa [← h.fract]]
  congr 1
  exact Finset.filter_congr fun k _ => A.ord_iff i k j

omit A in
lemma fract_sub_fract (a b : ℝ) :
    Int.fract (Int.fract a - Int.fract b) = Int.fract (a - b) := by
  rw [show Int.fract a - Int.fract b = a - b - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) by
      rw [Int.fract, Int.fract]; push_cast; ring,
    Int.fract_sub_intCast]

omit A in
lemma fract_diff {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) :
    Int.fract (a - b) = if b ≤ a then a - b else a - b + 1 :=
  by
  split_ifs with h
  · exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  · rw [← Int.fract_add_one]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩

omit A in
/-- the number of angles from `u 0` to `u i` and from there to `y` -/
lemma rk_add (i : ℕ) (y : ℝ) :
    ∃ m : ℤ, (rk q u 0 (u i) : ℤ) + rk q u i y = rk q u 0 y + q * m := by
  classical
  set b := Int.fract (u i - u 0) with hb
  set w := Int.fract (y - u 0) with hw
  set v : ℕ → ℝ := fun j => Int.fract (u j - u 0) with hv
  have e : ∀ z : ℝ, Int.fract (z - u i) = Int.fract (Int.fract (z - u 0) - b) := fun z => by
    rw [hb, fract_sub_fract]; congr 1; ring
  have b0 : 0 ≤ b := Int.fract_nonneg _; have b1 : b < 1 := Int.fract_lt_one _
  have w0 : 0 ≤ w := Int.fract_nonneg _; have w1 : w < 1 := Int.fract_lt_one _
  have v0 : ∀ j, 0 ≤ v j := fun j => Int.fract_nonneg _
  have v1 : ∀ j, v j < 1 := fun j => Int.fract_lt_one _
  have e1 : rk q u 0 (u i) = ((Finset.range q).filter fun j => v j < b).card := rfl
  have e2 : rk q u 0 y = ((Finset.range q).filter fun j => v j < w).card := rfl
  have e3 :
    rk q u i y =
      ((Finset.range q).filter fun j => Int.fract (v j - b) < Int.fract (w - b)).card :=
    by rw [rk]; congr 1; exact Finset.filter_congr fun j _ => by rw [e, e y]
  have s1 :
    ∀ P : ℕ → Prop,
      ∀ [DecidablePred P],
        (((Finset.range q).filter P).card : ℤ) =
          ∑ j ∈ Finset.range q, if P j then 1 else 0 :=
    fun P _ => by rw [Finset.card_filter]; push_cast; rfl
  rw [e1, e2, e3, s1, s1, s1]
  by_cases h : b ≤ w
  · refine ⟨0, ?_⟩
    rw [mul_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fract_diff w0 w1 b0 b1, ite_eq_left h, fract_diff (v0 j) (v1 j) b0 b1]
    have := v0 j; have := v1 j
    split_ifs <;>
      first
      | rfl
      | (exfalso; linarith)
  · refine ⟨1, ?_⟩
    have e4 : ((q : ℤ) * 1) = ∑ j ∈ Finset.range q, (1 : ℤ) := by simp
    rw [e4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fract_diff w0 w1 b0 b1, ite_eq_right h, fract_diff (v0 j) (v1 j) b0 b1]
    have := v0 j; have := v1 j
    split_ifs <;>
      first
      | rfl
      | (exfalso; linarith)

lemma rk_step (j : ℕ) :
    ∃ m : ℤ, (rk q u 0 (u (j + 1)) : ℤ) = rk q u 0 (u j) + rk q u 0 (u 1) + q * m :=
  by
  obtain ⟨m, hm⟩ := rk_add (q := q) (u := u) 1 (u (j + 1))
  have h := A.rk_next 0 j
  rw [zero_add] at h
  rw [← h] at hm
  exact ⟨-m, by linear_combination -hm⟩

lemma rk_mul (j : ℕ) : ∃ m : ℤ, (rk q u 0 (u j) : ℤ) = j * rk q u 0 (u 1) + q * m := by
  induction j with
  | zero => exact ⟨0, by simp [rk, not_lt.2 (Int.fract_nonneg _)]⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih; obtain ⟨m', hm'⟩ := A.rk_step j
    exact ⟨m + m', by rw [hm', hm]; push_cast; ring⟩

omit A in
lemma rk_lt {j : ℕ} (hj : j < q) : rk q u 0 (u j) < q :=
  by
  have h : rk q u 0 (u j) < (Finset.range q).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, Finset.mem_range.2 hj, lt_irrefl _⟩)
  rwa [Finset.card_range] at h

lemma rk_pos {j : ℕ} (hj : 0 < j) (hjq : j < q) : 0 < rk q u 0 (u j) := by
  refine Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 A.pos, ?_⟩⟩
  rw [sub_self, Int.fract_zero]
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_
  have h1 : Eqv (u 0) (u j) := eqv_of_fract (b := u 0) (by rw [sub_self, Int.fract_zero]; exact h)
  have := A.inj 0 A.pos j hjq h1; omega

lemma coprime : (rk q u 0 (u 1)).Coprime q := by
  set a := rk q u 0 (u 1) with ha
  by_contra hg
  have hq := A.pos
  set g := Nat.gcd a q with hgd
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have g1 : 2 ≤ g := by have : g ≠ 1 := hg; omega
  obtain ⟨b, hb⟩ : g ∣ q := Nat.gcd_dvd_right a q
  obtain ⟨d, hd⟩ : g ∣ a := Nat.gcd_dvd_left a q
  have b0 : 0 < b := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hb; omega
  have b1 : b < q := by rw [hb]; nlinarith
  obtain ⟨m, hm⟩ := A.rk_mul b
  have h1 := A.rk_pos b0 b1; have h2 := rk_lt (u := u) b1
  have h3 : (q : ℤ) ∣ rk q u 0 (u b) := by
    have hb' : (q : ℤ) = g * b := by exact_mod_cast hb
    refine ⟨d + m, ?_⟩
    rw [hm, ← ha, hd]; push_cast; linear_combination (-(d : ℤ)) * hb'
  have := Nat.le_of_dvd h1 (Int.natCast_dvd_natCast.1 h3)
  omega

end Ang

/-- **The combinatorial rotation number of a cycle of angles.** -/
theorem rot_comb (hq : 0 < q) (per : ∃ m : ℤ, 2 ^ (n * q) * θ = θ + m)
    (ex : ∀ j, 0 < j → j < q → ¬∃ m : ℤ, 2 ^ (n * j) * θ = θ + m)
    (ord :
      ∀ i j k : ℕ,
        Int.fract (2 ^ (n * j) * θ - 2 ^ (n * i) * θ) <
            Int.fract (2 ^ (n * k) * θ - 2 ^ (n * i) * θ) →
          Int.fract (2 ^ n * (2 ^ (n * j) * θ) - 2 ^ n * (2 ^ (n * i) * θ)) <
            Int.fract (2 ^ n * (2 ^ (n * k) * θ) - 2 ^ n * (2 ^ (n * i) * θ))) :
    ∃ (a : ℕ) (s : ℕ → ℝ),
      a.Coprime q ∧
        (∀ j < q, 0 ≤ s j ∧ s j < 1 ∧ ∃ (i : ℕ) (m : ℤ), s j = 2 ^ (n * i) * θ + m) ∧
          (∀ i j, i < j → j < q → s i < s j) ∧
            ∀ j < q, ∃ m : ℤ, 2 ^ n * s j = s ((j + a) % q) + m :=
  by
  set u : ℕ → ℝ := fun j => 2 ^ (n * j) * θ with hu
  have us : ∀ j, u (j + 1) = 2 ^ n * u j := fun j => by
    simp only [hu]
    rw [Nat.mul_succ, pow_add]; ring
  have uadd : ∀ i j, u (i + j) = 2 ^ (n * i) * u j := fun i j => by
    simp only [hu]
    rw [mul_add, pow_add]; ring
  have hone : ∀ i j, Eqv (u i) (u j) → Eqv (u (i + 1)) (u (j + 1)) := fun i j ⟨m, hm⟩ =>
    ⟨2 ^ n * m, by rw [us, us, hm]; push_cast; ring⟩
  have hper : ∀ j, Eqv (u (j + q)) (u j) := fun j =>
    by
    obtain ⟨m, hm⟩ := per
    exact ⟨2 ^ (n * j) * m, by
        rw [uadd]
        change 2 ^ (n * j) * (2 ^ (n * q) * θ) = 2 ^ (n * j) * θ + _
        rw [hm]
        push_cast
        ring⟩
  have hmul : ∀ i j k, Eqv (u i) (u j) → Eqv (u (i + k)) (u (j + k)) := fun i j k h => by
    induction k with
    | zero => exact h
    | succ k ih => exact hone _ _ ih
  have hinj : ∀ i j, i < j → j < q → ¬Eqv (u i) (u j) := fun i j hij hj h =>
    by
    obtain ⟨m, hm⟩ := hmul i j (q - j) h
    obtain ⟨m', hm'⟩ := hper 0
    rw [show j + (q - j) = 0 + q by omega, hm'] at hm
    refine ex (i + (q - j)) (by omega) (by omega) ⟨m' + m, ?_⟩
    have e : u 0 = θ := by simp [hu]
    rw [e] at hm
    change u (i + (q - j)) = _
    rw [hm]; push_cast; ring
  have A : Ang q u :=
    ⟨hq, hper, fun i hi j hj h =>
      by
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hinj i j h1 hj)
      · exact h1
      · obtain ⟨m, hm⟩ := h
        exact absurd ⟨-m, by rw [hm]; push_cast; ring⟩ (hinj j i h1 hi), fun i j k h => by
      rw [us, us, us]; exact ord i j k h, hone⟩
  let Θ : Set ℝ := {x | ∃ j, Eqv x (u j)}
  let K : ℝ → ℤ := fun x => q * ⌊x - u 0⌋ + rk q u 0 x
  have hrk : ∀ x y, Eqv x y → rk q u 0 x = rk q u 0 y := fun x y h => by
    rw [rk, rk, h.fract]
  have hKe : ∀ x y, Eqv x y → ∃ m : ℤ, K x = K y + q * m := fun x y h =>
    ⟨⌊x - u 0⌋ - ⌊y - u 0⌋, by simp only [K]; rw [hrk x y h]; ring⟩
  have hle : ∀ x, rk q u 0 x ≤ q := fun x =>
    (Finset.card_filter_le _ _).trans (Finset.card_range q).le
  have hdbl : ∀ x j, Eqv x (u j) → Eqv (2 ^ n * x) (u (j + 1)) := fun x j ⟨m, hm⟩ =>
    ⟨2 ^ n * m, by rw [us, hm]; push_cast; ring⟩
  refine
    (MilS.rot_of_index (Θ := Θ) (K := K) (p := n) (a := rk q u 0 (u 1)) hq A.coprime
          ⟨u 0, 0, 0, by simp⟩
          (fun x ⟨j, m, hm⟩ k => ⟨j, m + k, by rw [hm]; push_cast; ring⟩)
          (fun x ⟨j, h⟩ => ⟨j + 1, hdbl x j h⟩) (fun x _ y _ hxy => ?_) (fun x _ m => ?_)
          (fun x ⟨j, h⟩ => ?_) (fun x ⟨i, m, hm⟩ y ⟨j, m', hm'⟩ => ?_)
          (fun x ⟨j, m, hm⟩ => ?_)).elim
      fun s ⟨h1, h2, h3, h4⟩ =>
      ⟨_, s, A.coprime, fun j hj =>
        ⟨(h1 j hj).1, (h1 j hj).2, (h3 (s j) (h1 j hj).1 (h1 j hj).2).2 ⟨j, hj, rfl⟩⟩, h2,
        h4⟩
  · simp only [K]
    rcases (Int.floor_le_floor (show x - u 0 ≤ y - u 0 by linarith)).lt_or_eq with h | h
    · have h5 : (rk q u 0 x : ℤ) ≤ q := by exact_mod_cast hle x
      have h6 : (0 : ℤ) ≤ rk q u 0 y := Int.natCast_nonneg _
      have h7 : (0 : ℤ) < q := by exact_mod_cast hq
      nlinarith
    · rw [h]
      have h5 : rk q u 0 x ≤ rk q u 0 y :=
        Finset.card_le_card
          (Finset.monotone_filter_right _ fun j _ hj =>
            lt_trans hj (by rw [Int.fract, Int.fract, h]; linarith))
      have : (rk q u 0 x : ℤ) ≤ rk q u 0 y := by exact_mod_cast h5
      linarith
  · simp only [K]
    rw [hrk (x + m) x ⟨m, rfl⟩, show x + m - u 0 = x - u 0 + (m : ℝ) by ring,
      Int.floor_add_intCast];
    ring
  · obtain ⟨m1, e1⟩ := hKe _ _ (hdbl x j h)
    obtain ⟨m2, e2⟩ := hKe _ _ h
    obtain ⟨m3, e3⟩ := A.rk_step j
    refine ⟨m1 - m2 + ⌊u (j + 1) - u 0⌋ - ⌊u j - u 0⌋ + m3, ?_⟩
    rw [e1, e2]
    simp only [K]
    rw [e3]; ring
  · -- one orbit
    have h5 : ∀ i j : ℕ, Eqv (u (j + q * i)) (u j) := fun i j => by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨k, hk⟩ := ih; obtain ⟨k', hk'⟩ := hper (j + q * i)
        refine ⟨k + k', ?_⟩
        rw [show j + q * (i + 1) = j + q * i + q by ring, hk', hk]
        push_cast
        ring
    obtain ⟨k, hk⟩ := h5 i j
    have e : 2 ^ (n * (j + (q - 1) * i)) * u i = u j + k :=
      by
      rw [← uadd, ← hk]; congr 1
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    refine ⟨j + (q - 1) * i, m' - k - 2 ^ (n * (j + (q - 1) * i)) * m, ?_⟩
    rw [hm, hm', mul_add, e]; push_cast; ring
  · obtain ⟨k, hk⟩ := hper j
    refine ⟨k + 2 ^ (n * q) * m - m, ?_⟩
    have e : 2 ^ (n * q) * u j = u j + k := by rw [← uadd, add_comm]; exact hk
    rw [hm, mul_add, e]; push_cast; ring

end MLC.Bd
