/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Biased.SmallStep
public import Mathlib.Tactic.IntervalCases

/-!
TableStep.lean — steps of size r > 1/2: the table φ.

  Coordinates: x_j = 8(s_j + 2) ∈ [0, 24] for the three deletions, and 8r = 48 - x₁ - x₂ - x₃ > 4.
    The bound for the link of the
  j-th family is u_j = min(1, s_j + r), in the same coordinate min(24, 48 - x_k - x_l).

  * `cell_sound`          soundness of the check of one cell:  y ≤ G(φ) with φ interpolated
    linearly on the cell
  * `slotU`, `slotL`      the same for the cells of the infinite lattice,
    where the table is continued by tc(a,k) = tb(a, min(k,24))
  * `F3_le`, `Fm_le`      the sums of three table entries
  * `table_step`          φ₁ + φ₂ + φ₃ ≤ 0.  The unit cube of the triples (x₁, x₂,
    x₃) is cut into the corner {S ≤ 1}, the corner
                          {S ≥ 2} and an octahedron with its centre, where S is the sum of the
                            fractional parts.  On each of the
                          resulting tetrahedra all three φ_j are linear,
                            so the sum is a convex combination of checked sums.
-/

@[expose] public section

open Set

namespace FullEMC

open MatchingCertificate

/-! ### (i) One cell -/

/-- The inequality given by the bound `d` at the point `l u + m v + n w` of the cone spanned by `u,
  v, w`. -/
def Ineq (d : ℤ × ℤ × ℤ) (u v w : Vt) (l m n : ℝ) : Prop :=
  0 ≤ 76800000 * Gh (u.2.2.1 * l + v.2.2.1 * m + w.2.2.1 * n) (262144 * (u.2.2.2 * l + v.2.2.2 * m
    + w.2.2.2 * n)) +
    d.1 * Gh (u.2.1 * l + v.2.1 * m + w.2.1 * n) (262144 * (u.2.2.2 * l + v.2.2.2 * m + w.2.2.2 *
      n)) +
    d.2.1 * Gh (u.1 * l + v.1 * m + w.1 * n) (262144 * (u.2.2.2 * l + v.2.2.2 * m + w.2.2.2 * n)) +
    d.2.2 * (262144 * (u.2.2.2 * l + v.2.2.2 * m + w.2.2.2 * n)) ^ 8

lemma chkLeaf_sound {d : ℤ × ℤ × ℤ} {u v w : Vt} (h : chkLeaf d u v w = true) {l m n : ℝ} (hl : 0 ≤
    l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    Ineq d u v w l m n := by
  unfold chkLeaf chkD at h
  have h := chkT_sound hl hn hm h
  rw [eT_comp, eT_comp, eT_comp, (tri_powT _ _ _ 8).2] at h
  have e : ((262144 * u.2.2.2 : ℤ) : ℝ) * l + ((262144 * v.2.2.2 : ℤ) : ℝ) * m + ((262144 * w.2.2.2
    : ℤ) : ℝ) * n =
      262144 * (u.2.2.2 * l + v.2.2.2 * m + w.2.2.2 * n) := by
    push_cast
    ring
  rw [e] at h
  exact_mod_cast h

lemma chkCut_sound {L : List (ℤ × ℤ × ℤ)} {c : Cut} {u v w : Vt} (h : chkCut L c u v w = true) {l m
    n : ℝ} (hl : 0 ≤ l)
    (hm : 0 ≤ m) (hn : 0 ≤ n) : ∃ i, Ineq (nthD L i) u v w l m n := by
  induction c generalizing u v w l m n with
  | leaf d => exact ⟨d, chkLeaf_sound h hl hm hn⟩
  | e23 p q c₁ c₂ ih₁ ih₂ =>
    simp only [chkCut, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩ := h
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rcases le_total (n * p) (m * q) with hc | hc
    · obtain ⟨i, hi⟩ := ih₁ h1 hl (m := m - n * p / q) (by
        rw [sub_nonneg, div_le_iff₀ hq']
        exact hc) (n := n / q) (by positivity)
      refine ⟨i, ?_⟩
      have key : ∀ x y z : ℤ, (x : ℝ) * l + y * (m - n * p / q) + ((p * y + q * z : ℤ) : ℝ) * (n /
        q) = x * l + y * m + z * n := by
        intro x y z
        push_cast
        field_simp
        ring
      simpa only [Ineq, comb, key] using hi
    · obtain ⟨i, hi⟩ := ih₂ h2 hl (m := m / p) (by positivity) (n := n - m * q / p) (by
        rw [sub_nonneg, div_le_iff₀ hp']
        exact hc)
      refine ⟨i, ?_⟩
      have key : ∀ x y z : ℤ, (x : ℝ) * l + ((p * y + q * z : ℤ) : ℝ) * (m / p) + z * (n - m * q /
        p) = x * l + y * m + z * n := by
        intro x y z
        push_cast
        field_simp
        ring
      simpa only [Ineq, comb, key] using hi
  | e12 p q c₁ c₂ ih₁ ih₂ =>
    simp only [chkCut, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hq⟩, h1⟩, h2⟩ := h
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rcases le_total (m * p) (l * q) with hc | hc
    · obtain ⟨i, hi⟩ := ih₁ h1 (l := l - m * p / q) (by
        rw [sub_nonneg, div_le_iff₀ hq']
        exact hc) (m := m / q) (by positivity) hn
      refine ⟨i, ?_⟩
      have key : ∀ x y z : ℤ, (x : ℝ) * (l - m * p / q) + ((p * x + q * y : ℤ) : ℝ) * (m / q) + z *
        n = x * l + y * m + z * n := by
        intro x y z
        push_cast
        field_simp
        ring
      simpa only [Ineq, comb, key] using hi
    · obtain ⟨i, hi⟩ := ih₂ h2 (l := l / p) (by positivity) (m := m - l * q / p) (by
        rw [sub_nonneg, div_le_iff₀ hp']
        exact hc) hn
      refine ⟨i, ?_⟩
      have key : ∀ x y z : ℤ, ((p * x + q * y : ℤ) : ℝ) * (l / p) + y * (m - l * q / p) + z * n = x
        * l + y * m + z * n := by
        intro x y z
        push_cast
        field_simp
        ring
      simpa only [Ineq, comb, key] using hi

/-- The data of a point in a cell whose vertices have weight 1. -/
structure Pt (u v w : Vt) (l m n φ u₁ u₀ : ℝ) : Prop where
  hl : 0 ≤ l
  hm : 0 ≤ m
  hn : 0 ≤ n
  h1 : l + m + n = 1
  eu : u.2.2.2 = 1
  ev : v.2.2.2 = 1
  ew : w.2.2.2 = 1
  eφ : u.2.2.1 * l + v.2.2.1 * m + w.2.2.1 * n = 262144 * (φ + 2)
  e₁ : u.2.1 * l + v.2.1 * m + w.2.1 * n = 262144 * (u₁ + 2)
  e₀ : u.1 * l + v.1 * m + w.1 * n = 262144 * (u₀ + 2)

/-- The conclusion for the bound `d`:  `N D G(φ) ≥ D (A G(u₁) + B G(u₀)) + K`. -/
def Concl (d : ℤ × ℤ × ℤ) (φ u₁ u₀ : ℝ) : Prop :=
  0 ≤ 691200000000000 * G φ + d.1 * 9000000 * G u₁ + d.2.1 * 9000000 * G u₀ + d.2.2

lemma chk1_sound {L : List (ℤ × ℤ × ℤ)} {i : ℕ} {c : Cut} {u v w : Vt}
    (h : chk1 L i c u v w (gf u.2.2.1 v.2.2.1 w.2.2.1) (gf u.2.1 v.2.1 w.2.1) (gf u.1 v.1 w.1) =
      true) {l m n φ u₁ u₀ : ℝ}
    (hP : Pt u v w l m n φ u₁ u₀) : ∃ i, Concl (nthD L i) φ u₁ u₀ := by
  obtain ⟨hl, hm, hn, h1, eu, ev, ew, eφ, e₁, e₀⟩ := hP
  have fin : ∀ d : ℤ × ℤ × ℤ, 0 ≤ 76800000 * (262144 ^ 8 * (9000000 * G φ)) + d.1 * (262144 ^ 8 *
    (9000000 * G u₁)) +
      d.2.1 * (262144 ^ 8 * (9000000 * G u₀)) + d.2.2 * (262144 : ℝ) ^ 8 → Concl d φ u₁ u₀ := by
    intro d hd
    have h' : (0 : ℝ) ≤ 262144 ^ 8 * (691200000000000 * G φ + d.1 * 9000000 * G u₁ + d.2.1 *
      9000000 * G u₀ + d.2.2) := by linarith
    exact nonneg_of_mul_nonneg_right h' (by positivity)
  unfold chk1 at h
  cases hi : Nat.beq i 7 with
  | true =>
    rw [hi, Bool.cond_true] at h
    obtain ⟨j, hj⟩ := chkCut_sound h hl hm hn
    refine ⟨j, fin _ ?_⟩
    have e : ((u.2.2.2 : ℤ) : ℝ) * l + (v.2.2.2 : ℤ) * m + (w.2.2.2 : ℤ) * n = 1 := by
      rw [eu, ev, ew]
      push_cast
      linarith
    unfold Ineq at hj
    rw [e, eφ, e₁, e₀, mul_one, Gh_eq, Gh_eq, Gh_eq] at hj
    exact hj
  | false =>
    rw [hi, Bool.cond_false] at h
    refine ⟨i, fin _ ?_⟩
    have h := chkT_sound hl hn hm h
    rw [eT_pw h1, eT_gf h1 eφ, eT_gf h1 e₁, eT_gf h1 e₀] at h
    exact_mod_cast h

/-- **Soundness of the check of one cell.** -/
theorem cell_sound {h key : ℕ} {cuts : List (ℕ × Cut)} {u v w : Vt} (hc : okCell h key cuts u v w =
    true) {l m n φ u₁ u₀ y : ℝ}
    (hP : Pt u v w l m n φ u₁ u₀) (hs : Slot u₁ u₀ y) : y ≤ G φ := by
  simp only [okCell, chk5, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩ := hc
  have fin : ∀ L : List (ℤ × ℤ × ℤ), BdL L u₁ u₀ y → (∃ i, Concl (nthD L i) φ u₁ u₀) → y ≤ G φ := by
    rintro L hL ⟨i, hi⟩
    have := hL i
    unfold Bd at this
    unfold Concl at hi
    linarith
  rcases hs with hs | hs | hs | hs | hs
  · exact fin _ hs (chk1_sound c0 hP)
  · exact fin _ hs (chk1_sound c1 hP)
  · exact fin _ hs (chk1_sound c2 hP)
  · exact fin _ hs (chk1_sound c3 hP)
  · exact fin _ hs (chk1_sound c4 hP)

/-! ### Reading the kernel runs -/

lemma allLT_spec {f : ℕ → Bool} {n : ℕ} (h : allLT f n = true) {i : ℕ} (hi : i < n) : f i = true
    := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    change Bool.casesOn (motive := fun _ => Bool) (f n) false (allLT f n) = true at h
    cases hf : f n with
    | false => rw [hf] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hf] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
      · exact ih h h'
      · rw [h', hf]

lemma bif_spec {b c : Bool} (h : (bif b then c else true) = true) (hb : b = true) : c = true := by
  rw [hb] at h
  exact h

lemma okU_all {a k : ℕ} (h : a + 4 ≤ k) (hk : k < 24) : okU a k = true := by
  have ha : a < 20 := by omega
  have hb : Nat.ble (a + 4) k = true := Nat.ble_eq.mpr h
  interval_cases a
  · exact bif_spec (allLT_spec runU0 hk) hb
  · exact bif_spec (allLT_spec runU1 hk) hb
  · exact bif_spec (allLT_spec runU2 hk) hb
  · exact bif_spec (allLT_spec runU3 hk) hb
  · exact bif_spec (allLT_spec runU4 hk) hb
  · exact bif_spec (allLT_spec runU5 hk) hb
  · exact bif_spec (allLT_spec runU6 hk) hb
  · exact bif_spec (allLT_spec runU7 hk) hb
  · exact bif_spec (allLT_spec runU8 hk) hb
  · exact bif_spec (allLT_spec runU9 hk) hb
  · exact bif_spec (allLT_spec runU10 hk) hb
  · exact bif_spec (allLT_spec runU11 hk) hb
  · exact bif_spec (allLT_spec runU12 hk) hb
  · exact bif_spec (allLT_spec runU13 hk) hb
  · exact bif_spec (allLT_spec runU14 hk) hb
  · exact bif_spec (allLT_spec runU15 hk) hb
  · exact bif_spec (allLT_spec runU16 hk) hb
  · exact bif_spec (allLT_spec runU17 hk) hb
  · exact bif_spec (allLT_spec runU18 hk) hb
  · exact bif_spec (allLT_spec runU19 hk) hb

lemma okL_all {a k : ℕ} (h : a + 5 ≤ k) (hk : k < 24) : okL a k = true := by
  have ha : a < 19 := by omega
  have hb : Nat.ble (a + 5) k = true := Nat.ble_eq.mpr h
  interval_cases a
  · exact bif_spec (allLT_spec runL0 hk) hb
  · exact bif_spec (allLT_spec runL1 hk) hb
  · exact bif_spec (allLT_spec runL2 hk) hb
  · exact bif_spec (allLT_spec runL3 hk) hb
  · exact bif_spec (allLT_spec runL4 hk) hb
  · exact bif_spec (allLT_spec runL5 hk) hb
  · exact bif_spec (allLT_spec runL6 hk) hb
  · exact bif_spec (allLT_spec runL7 hk) hb
  · exact bif_spec (allLT_spec runL8 hk) hb
  · exact bif_spec (allLT_spec runL9 hk) hb
  · exact bif_spec (allLT_spec runL10 hk) hb
  · exact bif_spec (allLT_spec runL11 hk) hb
  · exact bif_spec (allLT_spec runL12 hk) hb
  · exact bif_spec (allLT_spec runL13 hk) hb
  · exact bif_spec (allLT_spec runL14 hk) hb
  · exact bif_spec (allLT_spec runL15 hk) hb
  · exact bif_spec (allLT_spec runL16 hk) hb
  · exact bif_spec (allLT_spec runL17 hk) hb
  · exact bif_spec (allLT_spec runL18 hk) hb

lemma tc_of_le {a k : ℕ} (h : k ≤ 24) : tc a k = tb a k := by
  rw [tc, Nat.ble_eq.mpr h, Bool.cond_true]

lemma tc_of_ge {a k : ℕ} (h : 24 ≤ k) : tc a k = tb a 24 := by
  rcases h.eq_or_lt with rfl | h
  · exact tc_of_le le_rfl
  · have : Nat.ble k 24 = false := by
      rw [Bool.eq_false_iff]
      intro h'
      exact absurd (Nat.ble_eq.mp h') (not_le.mpr h)
    rw [tc, this, Bool.cond_false]

lemma tc_le {a : ℕ} (k : ℕ) (ha : a ≤ 24) : (tc a k : ℝ) ≤ 786432 := by
  have key : ∀ k ≤ 24, tb a k ≤ 786432 := fun k hk =>
    Nat.ble_eq.mp (allLT_spec (allLT_spec runT (Nat.lt_succ_of_le ha)) (Nat.lt_succ_of_le hk))
  rcases le_total k 24 with h | h
  · rw [tc_of_le h]; exact_mod_cast key k h
  · rw [tc_of_ge h]; exact_mod_cast key 24 le_rfl

lemma cast_tb (n : ℕ) : ((Int.ofNat n : ℤ) : ℝ) = n
    := by rw [Int.ofNat_eq_natCast, Int.cast_natCast]

/-! ### The cells of the infinite lattice -/

/-- The edge `(a,24), (a+1,24)`: here `u₁ = 1`. -/
lemma edge_sound {a : ℕ} (ha : a ≤ 23) {l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n) (h1 : l + n = 1) {s y φ
    : ℝ} (e0 : 8 * (s + 2) = a + n)
    (eφ : l * tb a 24 + n * tb (a + 1) 24 = 262144 * (φ + 2)) (h : Slot 1 s y) : y ≤ G φ := by
  refine cell_sound (allLT_spec runE (Nat.lt_succ_of_le ha)) (l := l) (m := n) (n := 0) ⟨hl, hn,
    le_rfl, by linarith, rfl, rfl, rfl, ?_, ?_, ?_⟩ h
  · simp only [vt, cast_tb]
    linarith
  · simp only [vt, cast_sc]
    push_cast
    linear_combination 786432 * h1
  · simp only [vt, cast_sc]
    push_cast
    linear_combination 32768 * (a : ℝ) * h1 - 32768 * e0

/-- The cell `(a,k), (a,k+1), (a+1,k+1)` with weights `l, m, n`. -/
lemma slotU {a k : ℕ} (hk : a + 4 ≤ k) (ha : a ≤ 23) {l m n : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0
    ≤ n) (h1 : l + m + n = 1)
    {s r y φ : ℝ} (e0 : 8 * (s + 2) = a + n) (e1 : 8 * (s + r + 2) = k + m + n)
    (eφ : l * tc a k + m * tc a (k + 1) + n * tc (a + 1) (k + 1) = 262144 * (φ + 2)) (h : Slot (min
      1 (s + r)) s y) : y ≤ G φ := by
  rcases Nat.lt_or_ge k 24 with hk' | hk'
  · have hk2 : (k : ℝ) + 1 ≤ 24 := by exact_mod_cast hk'
    rw [min_eq_right (by linarith)] at h
    rw [tc_of_le hk'.le, tc_of_le hk', tc_of_le hk'] at eφ
    refine cell_sound (okU_all hk hk') (l := l) (m := m) (n := n) ⟨hl, hm, hn, h1, rfl, rfl, rfl,
      ?_, ?_, ?_⟩ h
    · simp only [vt, cast_tb]
      linarith
    · simp only [vt, cast_sc]
      push_cast
      linear_combination 32768 * (k : ℝ) * h1 - 32768 * e1
    · simp only [vt, cast_sc]
      push_cast
      linear_combination 32768 * (a : ℝ) * h1 - 32768 * e0
  · have hk2 : (24 : ℝ) ≤ k := by exact_mod_cast hk'
    rw [min_eq_left (by linarith)] at h
    rw [tc_of_ge hk', tc_of_ge (hk'.trans (Nat.le_succ k)), tc_of_ge (hk'.trans (Nat.le_succ k))]
      at eφ
    exact edge_sound ha (l := l + m) (n := n) (by linarith) hn h1 e0 (by linarith) h

/-- The cell `(a,k), (a+1,k), (a+1,k+1)` with weights `l, m, n`. -/
lemma slotL {a k : ℕ} (hk : a + 5 ≤ k) (ha : a ≤ 23) {l m n : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0
    ≤ n) (h1 : l + m + n = 1)
    {s r y φ : ℝ} (e0 : 8 * (s + 2) = a + (m + n)) (e1 : 8 * (s + r + 2) = k + n)
    (eφ : l * tc a k + m * tc (a + 1) k + n * tc (a + 1) (k + 1) = 262144 * (φ + 2)) (h : Slot (min
      1 (s + r)) s y) : y ≤ G φ := by
  rcases Nat.lt_or_ge k 24 with hk' | hk'
  · have hk2 : (k : ℝ) + 1 ≤ 24 := by exact_mod_cast hk'
    rw [min_eq_right (by linarith)] at h
    rw [tc_of_le hk'.le, tc_of_le hk'.le, tc_of_le hk'] at eφ
    refine cell_sound (okL_all hk hk') (l := l) (m := m) (n := n) ⟨hl, hm, hn, h1, rfl, rfl, rfl,
      ?_, ?_, ?_⟩ h
    · simp only [vt, cast_tb]
      linarith
    · simp only [vt, cast_sc]
      push_cast
      linear_combination 32768 * (k : ℝ) * h1 - 32768 * e1
    · simp only [vt, cast_sc]
      push_cast
      linear_combination 32768 * (a : ℝ) * h1 - 32768 * e0
  · have hk2 : (24 : ℝ) ≤ k := by exact_mod_cast hk'
    rw [min_eq_left (by linarith)] at h
    rw [tc_of_ge hk', tc_of_ge hk', tc_of_ge (hk'.trans (Nat.le_succ k))] at eφ
    exact edge_sound ha (l := l) (n := m + n) hl (by linarith) (by linarith) e0 (by linarith) h

/-! ### (ii) The sums of three entries -/

lemma F3_swap₁ (a b c : ℕ) : F3 a b c = F3 b a c := by
  unfold F3
  rw [show 48 - a - b = 48 - b - a by omega]
  ring

lemma F3_swap₂ (a b c : ℕ) : F3 a b c = F3 a c b := by
  unfold F3
  rw [show 48 - b - c = 48 - c - b by omega]
  ring

lemma F3_sorted {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 24) (h : a + b + c ≤ 44) : F3 a b
    c ≤ 1572864 := by
  have h1 := bif_spec (allLT_spec (allLT_spec run2a (i := a) (by omega)) (i :=
    b) (by omega)) (Nat.ble_eq.mpr hab)
  have h2 := bif_spec (allLT_spec h1 (i := c) (by omega)) (by
    rw [Nat.ble_eq.mpr hbc, Nat.ble_eq.mpr h]
    rfl)
  exact Nat.ble_eq.mp h2

/-- The sum of the three values of the table at an integer point. -/
lemma F3_le {a b c x y z : ℕ} (ha : a ≤ 24) (hb : b ≤ 24) (hc : c ≤ 24) (h : a + b + c ≤ 44) (hx :
    x + b + c = 48)
    (hy : y + a + c = 48) (hz : z + a + b = 48) : (tc a x + tc b y + tc c z : ℝ) ≤ 1572864 := by
  have key : F3 a b c ≤ 1572864 := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3
    · exact F3_sorted h1 h2 hc h
    · exact F3_sorted h1 h2 hc h
    · rw [F3_swap₂]; exact F3_sorted h3 h2 hb (by omega)
    · rw [F3_swap₂, F3_swap₁]; exact F3_sorted h3 h1 hb (by omega)
    · rw [F3_swap₁]; exact F3_sorted h1 h3 hc (by omega)
    · rw [F3_swap₁, F3_swap₂]; exact F3_sorted h2 h3 ha (by omega)
    · rw [F3_swap₁, F3_swap₂, F3_swap₁]; exact F3_sorted h2 h1 ha (by omega)
    · rw [F3_swap₁, F3_swap₂, F3_swap₁]; exact F3_sorted h2 h1 ha (by omega)
  unfold F3 at key
  rw [show 48 - b - c = x by omega, show 48 - a - c = y by omega,
    show 48 - a - b = z by omega] at key
  exact_mod_cast key

lemma Fm_swap₁ (a b c : ℕ) : Fm a b c = Fm b a c := by
  unfold Fm
  rw [show 47 - a - b = 47 - b - a by omega]
  ring

lemma Fm_swap₂ (a b c : ℕ) : Fm a b c = Fm a c b := by
  unfold Fm
  rw [show 47 - b - c = 47 - c - b by omega]
  ring

lemma Fm_sorted {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 23) (h : a + b + c ≤ 42) : Fm a b
    c ≤ 3145728 := by
  have h1 := bif_spec (allLT_spec (allLT_spec run2b (i := a) (by omega)) (i :=
    b) (by omega)) (Nat.ble_eq.mpr hab)
  have h2 := bif_spec (allLT_spec h1 (i := c) (by omega)) (by
    rw [Nat.ble_eq.mpr hbc, Nat.ble_eq.mpr h]
    rfl)
  exact Nat.ble_eq.mp h2

/-- Twice the sum of the three values at the centre of a cube. -/
lemma Fm_le {a b c x y z : ℕ} (ha : a ≤ 23) (hb : b ≤ 23) (hc : c ≤ 23) (h : a + b + c ≤ 42) (hx :
    x + b + c = 47)
    (hy : y + a + c = 47) (hz : z + a + b = 47) :
    ((tc a x + tc (a + 1) x) + (tc b y + tc (b + 1) y) + (tc c z + tc (c + 1) z) : ℝ) ≤ 3145728
      := by
  have key : Fm a b c ≤ 3145728 := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3
    · exact Fm_sorted h1 h2 hc h
    · exact Fm_sorted h1 h2 hc h
    · rw [Fm_swap₂]; exact Fm_sorted h3 h2 hb (by omega)
    · rw [Fm_swap₂, Fm_swap₁]; exact Fm_sorted h3 h1 hb (by omega)
    · rw [Fm_swap₁]; exact Fm_sorted h1 h3 hc (by omega)
    · rw [Fm_swap₁, Fm_swap₂]; exact Fm_sorted h2 h3 ha (by omega)
    · rw [Fm_swap₁, Fm_swap₂, Fm_swap₁]; exact Fm_sorted h2 h1 ha (by omega)
    · rw [Fm_swap₁, Fm_swap₂, Fm_swap₁]; exact Fm_sorted h2 h1 ha (by omega)
  unfold Fm at key
  rw [show 47 - b - c = x by omega, show 47 - a - c = y by omega,
    show 47 - a - b = z by omega] at key
  exact_mod_cast key

/-! ### The three kinds of slots

`k + 2 = 48 - a' - a''` where `a', a''` belong to the other two families. -/

/-- A convex combination of table entries is `2¹⁸ (φ + 2)` for some `φ ∈ [-2, 1]`. -/
lemma exists_phi {l m n A B C : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (h1 : l + m + n = 1) (hA
    : 0 ≤ A) (hA' : A ≤ 786432)
    (hB : 0 ≤ B) (hB' : B ≤ 786432) (hC : 0 ≤ C) (hC' : C ≤ 786432) :
    ∃ φ ∈ Icc (-2 : ℝ) 1, l * A + m * B + n * C = 262144 * (φ + 2) := by
  have e1 : 0 ≤ l * A + m * B + n * C := by positivity
  have e2 : l * A + m * B + n * C ≤ 786432 := by
    linarith [mul_le_mul_of_nonneg_left hA' hl, mul_le_mul_of_nonneg_left hB' hm,
      mul_le_mul_of_nonneg_left hC' hn]
  exact ⟨(l * A + m * B + n * C) / 262144 - 2, ⟨by linarith, by linarith⟩, by ring⟩

/-- The corner `S ≤ 1`; `f` is the own fractional part and `t` the sum of the other two. -/
lemma slot_lower {a k : ℕ} (hk : a + 4 ≤ k + 1) (ha : a ≤ 23) {f t s r y : ℝ} (hf : 0 ≤ f) (ht : 0
    ≤ t) (hS : f + t ≤ 1)
    (e0 : 8 * (s + 2) = a + f) (e1 : 8 * (s + r + 2) = k + 2 - t) (h : Slot (min 1 (s + r)) s y) :
    ∃ φ ∈ Icc (-2 : ℝ) 1, y ≤ G φ ∧
      t * tc a (k + 1) + (1 - f - t) * tc a (k + 2) + f * tc (a + 1) (k + 2) = 262144 * (φ + 2)
        := by
  obtain ⟨φ, hφ, e⟩ := exists_phi ht (by linarith : 0 ≤ 1 - f - t) hf (by ring) (Nat.cast_nonneg
    (tc a (k + 1)))
    (tc_le _ (by omega)) (Nat.cast_nonneg (tc a (k + 2))) (tc_le _ (by omega)) (Nat.cast_nonneg (tc
      (a + 1) (k + 2))) (tc_le _ (by omega))
  refine ⟨φ, hφ, slotU hk ha ht (by linarith : 0 ≤ 1 - f - t) hf (by ring) e0 ?_ e h, e⟩
  push_cast
  linarith

/-- The corner `S ≥ 2`; `g` is `1 -` the own fractional part, and `t` the sum of the other two such
  numbers. -/
lemma slot_upper {a k : ℕ} (hk : a + 5 ≤ k) (ha : a ≤ 23) {g t s r y : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hS : g + t ≤ 1)
    (e0 : 8 * (s + 2) = a + (1 - g)) (e1 : 8 * (s + r + 2) = k + t) (h : Slot (min 1 (s + r)) s y) :
    ∃ φ ∈ Icc (-2 : ℝ) 1, y ≤ G φ ∧
      g * tc a k + (1 - g - t) * tc (a + 1) k + t * tc (a + 1) (k + 1) = 262144 * (φ + 2) := by
  obtain ⟨φ, hφ, e⟩ := exists_phi hg (by linarith : 0 ≤ 1 - g - t) ht (by ring) (Nat.cast_nonneg
    (tc a k))
    (tc_le _ (by omega)) (Nat.cast_nonneg (tc (a + 1) k)) (tc_le _ (by omega)) (Nat.cast_nonneg (tc
      (a + 1) (k + 1))) (tc_le _ (by omega))
  exact ⟨φ, hφ,
    slotL hk ha hg (by linarith : 0 ≤ 1 - g - t) ht (by ring) (by linarith) (by linarith) e h, e⟩

/-- The octahedron `1 ≤ S ≤ 2`.  Here `p = max(0, 1 - t)` and `q = max(0, t - 1)`. -/
lemma slot_mid {a k : ℕ} (hk : a + 4 ≤ k) (ha : a ≤ 23) {f t s r y : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hS1 : 1 ≤ f + t)
    (hS2 : f + t ≤ 2) (e0 : 8 * (s + 2) = a + f) (e1 : 8 * (s + r + 2) = k + 2 - t) (h : Slot (min
      1 (s + r)) s y) :
    ∃ φ ∈ Icc (-2 : ℝ) 1, y ≤ G φ ∧ ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ q = p + t - 1 ∧ (p = 0 ∨ q = 0) ∧
      p * tc (a + 1) (k + 2) + q * tc a k + (1 - f - q) * tc a (k + 1) + (f - p) * tc (a + 1) (k +
        1) = 262144 * (φ + 2) := by
  rcases le_total t 1 with ht | ht
  · obtain ⟨φ, hφ, e⟩ := exists_phi (by linarith : 0 ≤ 1 - f) (by linarith : 0 ≤ f + t - 1) (by
    linarith : 0 ≤ 1 - t) (by ring)
      (Nat.cast_nonneg (tc a (k + 1))) (tc_le _ (by omega)) (Nat.cast_nonneg (tc (a + 1) (k + 1)))
        (tc_le _ (by omega))
      (Nat.cast_nonneg (tc (a + 1) (k + 2))) (tc_le _ (by omega))
    refine ⟨φ, hφ, slotL (k := k + 1) (by omega) ha (by linarith : 0 ≤ 1 - f) (by linarith : 0 ≤ f
      + t - 1) (by linarith : 0 ≤ 1 - t)
      (by ring) (by linarith) (by push_cast; linarith) e h, 1 - t, 0, by linarith, le_rfl, by ring,
        Or.inr rfl, ?_⟩
    linear_combination e
  · obtain ⟨φ, hφ, e⟩ := exists_phi (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t - f) hf (by
    ring)
      (Nat.cast_nonneg (tc a k)) (tc_le _ (by omega)) (Nat.cast_nonneg (tc a (k + 1))) (tc_le _ (by
        omega))
      (Nat.cast_nonneg (tc (a + 1) (k + 1))) (tc_le _ (by omega))
    refine ⟨φ, hφ, slotU hk ha (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t - f) hf (by ring)
      e0 (by linarith) e h,
      0, t - 1, le_rfl, by linarith, by ring, Or.inl rfl, ?_⟩
    linear_combination e

/-- Integer and fractional part, with `24 = 23 + 1`. -/
lemma exists_frac {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 24) : ∃ a : ℕ, ∃ f : ℝ,
    a ≤ 23 ∧ 0 ≤ f ∧ f ≤ 1 ∧ x = a + f := by
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨23, 1, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  · refine ⟨⌊x⌋₊, x - ⌊x⌋₊, ?_, ?_, ?_, by ring⟩
    · have : ⌊x⌋₊ < 24 := (Nat.floor_lt h0).mpr (by exact_mod_cast h1)
      omega
    · linarith [Nat.floor_le h0]
    · linarith [Nat.lt_floor_add_one x]

/-- **A step `r > 1/2`.** -/
theorem table_step {s₁ s₂ s₃ r y₁ y₂ y₃ : ℝ} (h₁ : s₁ ∈ Icc (-2 : ℝ) 1) (h₂ : s₂ ∈ Icc (-2 : ℝ) 1)
    (h₃ : s₃ ∈ Icc (-2 : ℝ) 1)
    (hr : s₁ + s₂ + s₃ + r = 0) (hr2 : 1 / 2 < r) (k₁ : Slot (min 1 (s₁ + r)) s₁ y₁) (k₂ : Slot
      (min 1 (s₂ + r)) s₂ y₂)
    (k₃ : Slot (min 1 (s₃ + r)) s₃ y₃) : ∃ t₁ ∈ Icc (-2 : ℝ) 1, ∃ t₂ ∈ Icc (-2 : ℝ) 1,
      ∃ t₃ ∈ Icc (-2 : ℝ) 1,
      y₁ ≤ G t₁ ∧ y₂ ≤ G t₂ ∧ y₃ ≤ G t₃ ∧ t₁ + t₂ + t₃ ≤ 0 := by
  obtain ⟨a₁, f₁, A₁, B₁, C₁, D₁⟩ := exists_frac (x := 8 * (s₁ + 2)) (by linarith [h₁.1]) (by
    linarith [h₁.2])
  obtain ⟨a₂, f₂, A₂, B₂, C₂, D₂⟩ := exists_frac (x := 8 * (s₂ + 2)) (by linarith [h₂.1]) (by
    linarith [h₂.2])
  obtain ⟨a₃, f₃, A₃, B₃, C₃, D₃⟩ := exists_frac (x := 8 * (s₃ + 2)) (by linarith [h₃.1]) (by
    linarith [h₃.2])
  obtain ⟨K₁, E₁⟩ : ∃ K₁ : ℕ, K₁ + a₂ + a₃ = 46 := ⟨46 - a₂ - a₃, by omega⟩
  obtain ⟨K₂, E₂⟩ : ∃ K₂ : ℕ, K₂ + a₁ + a₃ = 46 := ⟨46 - a₁ - a₃, by omega⟩
  obtain ⟨K₃, E₃⟩ : ∃ K₃ : ℕ, K₃ + a₁ + a₂ = 46 := ⟨46 - a₁ - a₂, by omega⟩
  have E₁' : (K₁ : ℝ) + a₂ + a₃ = 46 := by exact_mod_cast E₁
  have E₂' : (K₂ : ℝ) + a₁ + a₃ = 46 := by exact_mod_cast E₂
  have E₃' : (K₃ : ℝ) + a₁ + a₂ = 46 := by exact_mod_cast E₃
  -- the position of the link: `8(s_j + r + 2) = K_j + 2 - (f_k + f_l)`
  have P₁ : 8 * (s₁ + r + 2) = K₁ + 2 - (f₂ + f₃) := by linarith
  have P₂ : 8 * (s₂ + r + 2) = K₂ + 2 - (f₁ + f₃) := by linarith
  have P₃ : 8 * (s₃ + r + 2) = K₃ + 2 - (f₁ + f₂) := by linarith
  -- the number of steps is more than 4
  have hl : (a₁ : ℝ) + a₂ + a₃ + (f₁ + f₂ + f₃) < 44 := by linarith
  rcases le_total (f₁ + f₂ + f₃) 1 with hS | hS
  · -- the corner S ≤ 1
    have hN : a₁ + a₂ + a₃ ≤ 43 := by
      have : (a₁ : ℝ) + a₂ + a₃ < 44 := by linarith
      have : a₁ + a₂ + a₃ < 44 := by exact_mod_cast this
      omega
    obtain ⟨t₁, T₁, U₁, V₁⟩ := slot_lower (k := K₁) (by omega) A₁ B₁ (by linarith : 0 ≤ f₂ + f₃)
      (by linarith) D₁ P₁ k₁
    obtain ⟨t₂, T₂, U₂, V₂⟩ := slot_lower (k := K₂) (by omega) A₂ B₂ (by linarith : 0 ≤ f₁ + f₃)
      (by linarith) D₂ P₂ k₂
    obtain ⟨t₃, T₃, U₃, V₃⟩ := slot_lower (k := K₃) (by omega) A₃ B₃ (by linarith : 0 ≤ f₁ + f₂)
      (by linarith) D₃ P₃ k₃
    refine ⟨t₁, T₁, t₂, T₂, t₃, T₃, U₁, U₂, U₃, ?_⟩
    have W₀ := F3_le (a := a₁) (b := a₂) (c := a₃) (x := K₁ + 2) (y := K₂ + 2) (z :=
      K₃ + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₁ := F3_le (a := a₁ + 1) (b := a₂) (c := a₃) (x := K₁ + 2) (y := K₂ + 1) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₂ := F3_le (a := a₁) (b := a₂ + 1) (c := a₃) (x := K₁ + 1) (y := K₂ + 2) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₃ := F3_le (a := a₁) (b := a₂) (c := a₃ + 1) (x := K₁ + 1) (y := K₂ + 1) (z :=
      K₃ + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    linarith [mul_le_mul_of_nonneg_left W₀ (by linarith : 0 ≤ 1 - (f₁ + f₂ + f₃)),
      mul_le_mul_of_nonneg_left W₁ B₁,
      mul_le_mul_of_nonneg_left W₂ B₂, mul_le_mul_of_nonneg_left W₃ B₃]
  rcases le_total 2 (f₁ + f₂ + f₃) with hS' | hS'
  · -- the corner S ≥ 2
    have hN : a₁ + a₂ + a₃ ≤ 41 := by
      have : (a₁ : ℝ) + a₂ + a₃ < 42 := by linarith
      have : a₁ + a₂ + a₃ < 42 := by exact_mod_cast this
      omega
    obtain ⟨t₁, T₁, U₁, V₁⟩ := slot_upper (k := K₁) (g := 1 - f₁) (t :=
      (1 - f₂) + (1 - f₃)) (by omega) A₁ (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) k₁
    obtain ⟨t₂, T₂, U₂, V₂⟩ := slot_upper (k := K₂) (g := 1 - f₂) (t :=
      (1 - f₁) + (1 - f₃)) (by omega) A₂ (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) k₂
    obtain ⟨t₃, T₃, U₃, V₃⟩ := slot_upper (k := K₃) (g := 1 - f₃) (t :=
      (1 - f₁) + (1 - f₂)) (by omega) A₃ (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) k₃
    refine ⟨t₁, T₁, t₂, T₂, t₃, T₃, U₁, U₂, U₃, ?_⟩
    have W₀ := F3_le (a := a₁ + 1) (b := a₂ + 1) (c := a₃ + 1) (x := K₁) (y := K₂) (z :=
      K₃) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₁ := F3_le (a := a₁) (b := a₂ + 1) (c := a₃ + 1) (x := K₁) (y := K₂ + 1) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₂ := F3_le (a := a₁ + 1) (b := a₂) (c := a₃ + 1) (x := K₁ + 1) (y := K₂) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₃ := F3_le (a := a₁ + 1) (b := a₂ + 1) (c := a₃) (x := K₁ + 1) (y := K₂ + 1) (z :=
      K₃) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    linarith [mul_le_mul_of_nonneg_left W₀ (by linarith : 0 ≤ f₁ + f₂ + f₃ - 2),
      mul_le_mul_of_nonneg_left W₁ (by linarith : 0 ≤ 1 - f₁), mul_le_mul_of_nonneg_left W₂ (by
        linarith : 0 ≤ 1 - f₂),
      mul_le_mul_of_nonneg_left W₃ (by linarith : 0 ≤ 1 - f₃)]
  · -- the octahedron
    have hN : a₁ + a₂ + a₃ ≤ 42 := by
      have : (a₁ : ℝ) + a₂ + a₃ < 43 := by linarith
      have : a₁ + a₂ + a₃ < 43 := by exact_mod_cast this
      omega
    obtain ⟨t₁, T₁, U₁, p₁, q₁, pp₁, qq₁, e₁, o₁, V₁⟩ := slot_mid (k := K₁) (t :=
      f₂ + f₃) (by omega) A₁ B₁ C₁ (by linarith)
      (by linarith) D₁ P₁ k₁
    obtain ⟨t₂, T₂, U₂, p₂, q₂, pp₂, qq₂, e₂, o₂, V₂⟩ := slot_mid (k := K₂) (t :=
      f₁ + f₃) (by omega) A₂ B₂ C₂ (by linarith)
      (by linarith) D₂ P₂ k₂
    obtain ⟨t₃, T₃, U₃, p₃, q₃, pp₃, qq₃, e₃, o₃, V₃⟩ := slot_mid (k := K₃) (t :=
      f₁ + f₂) (by omega) A₃ B₃ C₃ (by linarith)
      (by linarith) D₃ P₃ k₃
    refine ⟨t₁, T₁, t₂, T₂, t₃, T₃, U₁, U₂, U₃, ?_⟩
    have W₁ := F3_le (a := a₁ + 1) (b := a₂) (c := a₃) (x := K₁ + 2) (y := K₂ + 1) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₂ := F3_le (a := a₁) (b := a₂ + 1) (c := a₃) (x := K₁ + 1) (y := K₂ + 2) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have W₃ := F3_le (a := a₁) (b := a₂) (c := a₃ + 1) (x := K₁ + 1) (y := K₂ + 1) (z :=
      K₃ + 2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have X₁ := F3_le (a := a₁) (b := a₂ + 1) (c := a₃ + 1) (x := K₁) (y := K₂ + 1) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have X₂ := F3_le (a := a₁ + 1) (b := a₂) (c := a₃ + 1) (x := K₁ + 1) (y := K₂) (z :=
      K₃ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have X₃ := F3_le (a := a₁ + 1) (b := a₂ + 1) (c := a₃) (x := K₁ + 1) (y := K₂ + 1) (z :=
      K₃) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have M := Fm_le (a := a₁) (b := a₂) (c := a₃) (x := K₁ + 1) (y := K₂ + 1) (z :=
      K₃ + 1) A₁ A₂ A₃ hN (by omega) (by omega) (by omega)
    -- the weight of the centre
    have hw : 0 ≤ 1 - (p₁ + q₁) - (p₂ + q₂) - (p₃ + q₃) := by
      rcases o₁ with o₁ | o₁ <;> rcases o₂ with o₂ | o₂ <;> rcases o₃ with o₃ | o₃ <;> linarith
    have S₁ := mul_le_mul_of_nonneg_left W₁ pp₁
    have S₂ := mul_le_mul_of_nonneg_left W₂ pp₂
    have S₃ := mul_le_mul_of_nonneg_left W₃ pp₃
    have R₁ := mul_le_mul_of_nonneg_left X₁ qq₁
    have R₂ := mul_le_mul_of_nonneg_left X₂ qq₂
    have R₃ := mul_le_mul_of_nonneg_left X₃ qq₃
    have Q := mul_le_mul_of_nonneg_left M hw
    subst e₁ e₂ e₃
    linarith

end FullEMC
