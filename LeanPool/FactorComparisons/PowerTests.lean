/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Marker

/-!
# Recovering the four parameters of a marker probe

At the critical level only one of the two asymmetric tests succeeds. The symmetric tests
recover the two endpoints and the remaining exponent.
-/

@[expose] public section

namespace FactorBound.PowerTests

variable {s k : ℕ}

theorem bounds (w : Code s) :
    g w + 1 < tau w ∧ tau w ≤ A w ∧ tau w ≤ B w ∧ A w < s ∧ B w < s := by
  have := w.1.isLt
  have := w.2.1.isLt
  have := w.2.2.1.isLt
  have := w.2.2.2.isLt
  unfold g A B tau
  omega

theorem tau_lt (w : Code s) : tau w < s := w.1.isLt

private lemma power_lt (hk : 2 ≤ k) {i j : ℕ} (h : i < j) : k ^ i < k ^ j :=
  Nat.pow_lt_pow_right (by omega) h

private lemma power_le (hk : 2 ≤ k) {i j : ℕ} (h : i ≤ j) : k ^ i ≤ k ^ j :=
  Nat.pow_le_pow_right (by omega) h

private lemma power_double (hk : 2 ≤ k) (i : ℕ) : k ^ i * 2 ≤ k ^ (i + 1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hk

private lemma power_mod (k : ℕ) {i j : ℕ} (h : i ≤ j) : k ^ j % k ^ i = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow k h)

theorem n_bounds (hk : 2 ≤ k) (w : Code s) :
    k ^ (tau w - 1) < n k w ∧ n k w < k ^ (tau w) := by
  have hw := bounds w
  have p : 0 < k^(g w) := Nat.pow_pos (by omega)
  have lt := power_lt hk (show g w < tau w-1 by omega)
  have e := power_double hk (tau w-1)
  rw [show tau w-1+1 = tau w by omega] at e
  unfold n
  omega

theorem n_pos (hk : 2 ≤ k) (w : Code s) : 0 < n k w :=
  lt_of_le_of_lt (Nat.zero_le _) (n_bounds hk w).1

theorem b_add (hk : 2 ≤ k) (w : Code s) : b k w + n k w = k ^ (B w) := by
  have hw := bounds w
  have p := lt_of_lt_of_le (n_bounds hk w).2 (power_le hk (show tau w ≤ B w by omega))
  exact Nat.sub_add_cancel p.le

theorem b_pos (hk : 2 ≤ k) (w : Code s) : 0 < b k w := by
  have hw := bounds w
  have p := lt_of_lt_of_le (n_bounds hk w).2 (power_le hk (show tau w ≤ B w by omega))
  have e := b_add hk w
  omega

/-- The length is divisible by k^g and not by k^(g+1), for any radix k ≥ 2. -/
theorem length_dvd (hk : 2 ≤ k) (w : Code s) (l : ℕ) : k ^ l ∣ n k w ↔ l ≤ g w := by
  have hw := bounds w
  constructor
  · intro H
    by_contra! bad
    have v : k^(g w+1) ∣ n k w := dvd_trans (pow_dvd_pow k bad) H
    have u : k^(g w+1) ∣ k^(tau w-1) := pow_dvd_pow k (by omega)
    have d : k^(g w+1) ∣ k^(g w) := (Nat.dvd_add_iff_right u).mpr v
    exact (not_le.mpr (power_lt hk (Nat.lt_succ_self _)))
      (Nat.le_of_dvd (Nat.pow_pos (by omega)) d)
  · intro H
    exact dvd_add (pow_dvd_pow k (show l ≤ tau w-1 by omega)) (pow_dvd_pow k H)

/-- At all levels, unshifted starts are aligned exactly through g. -/
theorem align (hk : 2 ≤ k) (w : Code s) (l : ℕ) :
    a k w % (k ^ l) = b k w % (k ^ l) ↔ l ≤ g w := by
  have hw := bounds w
  constructor
  · intro H
    by_contra! bad
    let i := g w+1
    have hi : i ≤ l := bad
    have eq : a k w % (k^i) = b k w % (k^i) := Nat.ModEq.of_dvd (pow_dvd_pow k hi)
      (show a k w ≡ b k w [MOD k^l] from H)
    have va : a k w % (k^i) = 0 := power_mod k (show i ≤ A w by unfold i; omega)
    have vb : k^i ∣ b k w := Nat.dvd_of_mod_eq_zero (eq.symm.trans va)
    have vd : k^i ∣ b k w + n k w := by
      rw [b_add hk]
      exact pow_dvd_pow k (show i ≤ B w by unfold i; omega)
    have := (length_dvd hk w i).mp ((Nat.dvd_add_iff_right vb).mpr vd)
    unfold i at this
    omega
  · intro H
    have va : a k w % (k^l) = 0 := power_mod k (show l ≤ A w by omega)
    have vd : k^l ∣ b k w + n k w := by
      rw [b_add hk]
      exact pow_dvd_pow k (show l ≤ B w by omega)
    have vb : k^l ∣ b k w := (Nat.dvd_add_iff_left ((length_dvd hk w l).mpr H)).mpr vd
    exact va.trans (Nat.mod_eq_zero_of_dvd vb).symm

private lemma small_window (hk : 2 ≤ k) (w : Code s) {l : ℕ} (hl : l < tau w) :
    k ^ l < n k w :=
  lt_of_le_of_lt (power_le hk (show l ≤ tau w-1 by omega)) (n_bounds hk w).1

theorem high (hk : 2 ≤ k) (w : Code s) {l : ℕ} (hl : tau w ≤ l) : n k w < k ^ l :=
  lt_of_lt_of_le (n_bounds hk w).2 (power_le hk hl)

/-- At levels below tau even an entire period is too short. -/
theorem low (hk : 2 ≤ k) (w : Code s) {l : ℕ} (hl : l < tau w) (u x : ℕ) :
    ¬ clear (k ^ l) u (n k w) x := by
  have hb : k^l < u % (k^l) + n k w :=
    lt_of_lt_of_le (small_window hk w hl) (Nat.le_add_left _ _)
  rintro (h | h)
  · exact (not_le.mpr hb) h.2.2
  · exact (not_lt.mpr hb.le) h.2

private theorem left_slack (hk : 2 ≤ k) (w : Code s) {l : ℕ} (hl : tau w ≤ l) :
    a k w % (k ^ l) + n k w < k ^ l := by
  by_cases h : l ≤ A w
  · rw [a, power_mod k h, Nat.zero_add]
    exact high hk w hl
  · have hw := bounds w
    have e := power_lt hk (show A w < l by omega)
    have d := power_le hk (show A w+1 ≤ l by omega)
    have f := power_double hk (A w)
    have hn := high hk w (show tau w ≤ A w by omega)
    rw [a, Nat.mod_eq_of_lt e]
    omega

private lemma residue_endpoint {p z r : ℕ} (hr : 0 < r) (hs : r < p)
    (dvd : p ∣ z + r) : z % p + r = p := by
  have hmod : (z%p+r)%p = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ←Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd dvd
  have hz : z%p < p := Nat.mod_lt z (by omega)
  have dv := Nat.dvd_of_mod_eq_zero hmod
  have lo := Nat.le_of_dvd (by omega) dv
  by_contra! hne
  have dp : p ∣ (z%p+r)-p := Nat.dvd_sub dv dvd_rfl
  have := Nat.le_of_dvd (by omega) dp
  omega

/-- The reference track starts on a marker through A. At each high level
offset 1 succeeds, and offset 0 succeeds precisely after A. -/
theorem clear_left (hk : 2 ≤ k) (w : Code s) {l : ℕ} (hl : tau w ≤ l) (x : ℕ) :
    clear (k ^ l) (a k w) (n k w) x ↔ x = 1 ∨ (x = 0 ∧ A w < l) := by
  have h := left_slack hk w hl
  unfold clear
  by_cases e : l ≤ A w
  · have hr : a k w % k^l = 0 := power_mod k e
    omega
  · have hlt := power_lt hk (show A w < l by omega)
    have hr : a k w % k^l = k^(A w) := Nat.mod_eq_of_lt hlt
    have hp : 0 < k^(A w) := Nat.pow_pos (by omega)
    omega

/-- The second track ends exactly at a marker through B. At each high
level offset 0 succeeds, and offset 1 succeeds precisely after B. -/
theorem clear_right (hk : 2 ≤ k) (w : Code s) {l : ℕ} (hl : tau w ≤ l) (y : ℕ) :
    clear (k ^ l) (b k w) (n k w) y ↔ y = 0 ∨ (y = 1 ∧ B w < l) := by
  have hn := high hk w hl
  have he := b_add hk w
  unfold clear
  by_cases e : l ≤ B w
  · have dvd : k^l ∣ b k w + n k w := he.symm ▸ pow_dvd_pow k e
    have hr := residue_endpoint (n_pos hk w) hn dvd
    omega
  · have hlt := power_lt hk (show B w < l by omega)
    have hp := b_pos hk w
    have hr := Nat.mod_eq_of_lt (show b k w < k^l by omega)
    omega

theorem test10 (hk : 2 ≤ k) (w : Code s) (l : ℕ) :
    test k w l 1 0 ↔ tau w ≤ l := by
  by_cases h : tau w ≤ l
  · rw [test, acceptsAt, clear_left hk w h, clear_right hk w h]
    omega
  · have hn := low hk w (show l < tau w by omega) (a k w) 1
    unfold test acceptsAt
    rw [iff_false_intro hn, false_and, or_false]
    omega

theorem test01 (hk : 2 ≤ k) (w : Code s) (l : ℕ) :
    test k w l 0 1 ↔ A w < l ∧ B w < l := by
  have hw := bounds w
  by_cases h : tau w ≤ l
  · rw [test, acceptsAt, clear_left hk w h, clear_right hk w h]
    omega
  · have hn := low hk w (show l < tau w by omega) (a k w) 0
    unfold test acceptsAt
    rw [iff_false_intro hn, false_and, or_false]
    omega

lemma test01_first (hk : 2 ≤ k) (w : Code s) (l : ℕ) (hl : l ≤ tau w) :
    ¬ test k w l 0 1 := by
  rw [test01 hk]
  have hw := bounds w
  omega

theorem test00 (hk : 2 ≤ k) (w : Code s) (l : ℕ) :
    test k w l 0 0 ↔ l ≤ g w ∨ A w < l := by
  have hw := bounds w
  rw [test, acceptsAt, align hk]
  by_cases h : tau w ≤ l
  · rw [clear_left hk w h, clear_right hk w h]
    omega
  · have hn := low hk w (show l < tau w by omega) (a k w) 0
    rw [iff_false_intro hn, false_and, or_false]
    omega

theorem test11 (hk : 2 ≤ k) (w : Code s) (l : ℕ) :
    test k w l 1 1 ↔ l ≤ g w ∨ B w < l := by
  have hw := bounds w
  rw [test, acceptsAt, align hk]
  by_cases h : tau w ≤ l
  · rw [clear_left hk w h, clear_right hk w h]
    omega
  · have hn := low hk w (show l < tau w by omega) (a k w) 1
    rw [iff_false_intro hn, false_and, or_false]
    omega

private theorem recover {s i j a b : ℕ} (ha : i < a) (hb : j < b)
    (hu : a < s) (hv : b < s)
    (h : ∀ l < s, (l ≤ i ∨ a < l) ↔ (l ≤ j ∨ b < l)) : i = j ∧ a = b := by
  have e := h (i+1) (by omega)
  have f := h (j+1) (by omega)
  have u := h a hu
  have v := h b hv
  omega

private lemma coordinates {u v : Code s} (ht : tau u = tau v)
    (hg : g u = g v) (ha : A u = A v) (hb : B u = B v) : u = v := by
  rcases u with ⟨i, x, y, z⟩
  rcases v with ⟨j, p, q, r⟩
  have hij : i = j := Fin.ext ht
  subst j
  have hxp : x = p := Fin.ext hg
  have hyq : y = q := Fin.ext (Nat.add_left_cancel ha)
  have hzr : z = r := Fin.ext (Nat.add_left_cancel hb)
  rw [hxp, hyq, hzr]

/-- The three probes recover all four parameters. The endpoint levels may
coincide with one another and with the threshold. -/
theorem separate (hk : 2 ≤ k) {u v : Code s}
    (h : ∀ l < s, ∀ x ≤ 1, ∀ y ≤ 1, test k u l x y ↔ test k v l x y) : u = v := by
  have hu := bounds u
  have hv := bounds v
  have hh : tau u = tau v := by
    have e := h (tau u) (by omega) 1 (by decide) 0 (by decide)
    have f := h (tau v) (by omega) 1 (by decide) 0 (by decide)
    rw [test10 hk, test10 hk] at e f
    omega
  have ea : g u = g v ∧ A u = A v := by
    apply recover (s:=s) (by omega) (by omega) (by omega) (by omega)
    intro l hl
    rw [←test00 hk, ←test00 hk]
    exact h l hl 0 (by decide) 0 (by decide)
  have eb : g u = g v ∧ B u = B v := by
    apply recover (s:=s) (by omega) (by omega) (by omega) (by omega)
    intro l hl
    rw [←test11 hk, ←test11 hk]
    exact h l hl 1 (by decide) 1 (by decide)
  exact coordinates hh ea.1 ea.2 eb.2

end FactorBound.PowerTests
