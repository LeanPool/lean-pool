/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvP
public import LeanPool.MandelbrotLocalConnectivity.WuC

/-!
# Waves, IX: the fan of the words

Package W4, E4. The rays `2^i h_ω(h₀² s')` of the words `ω` of `r` digits end in the island `Il …
i r` (`Cx.word_marks`). Ordered by the numbers of the words, and continued with period `2^r`, they
are a `Fan`.

* `wd r m`: the word of `r` digits with the number `m`; `hw_low`, `hw_high`: words that begin with
  equal digits;
* `Fa`: the angles; **`Cx.fan`**: the fan; `fa_turn`: `f^{r P}` maps all these rays onto the ray
  `2^i h₀² s'`;
* `Cx.fa_low`, `Cx.fa_high`: the angles with the numbers `7` and `2^r - 7`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-! ## 1. The words -/

/-- the word of `r` digits with the number `m` -/
def wd : ℕ → ℕ → List Bool
  | 0, _ => []
  | r + 1, m => decide (2 ^ r ≤ m) :: wd r (m % 2 ^ r)

lemma wd_len (r : ℕ) : ∀ m, (wd r m).length = r := by
  induction r with
  | zero => intro m; rfl
  | succ r ih => intro m; rw [wd, List.length_cons, ih]

lemma wd_nm (r : ℕ) : ∀ m < 2 ^ r, nm (wd r m) = m := by
  induction r with
  | zero =>
    intro m hm; have : m = 0 := by simpa using hm
    subst this; rfl
  | succ r ih =>
    intro m hm
    rw [wd, nm_cons, wd_len, ih _ (Nat.mod_lt _ (by positivity))]
    by_cases h : 2 ^ r ≤ m
    · have h1 : m % 2 ^ r = m - 2 ^ r := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by rw [pow_succ] at hm; omega)]
      simp only [h, decide_true, ite_true, one_mul, h1]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, zero_mul, zero_add];
      exact Nat.mod_eq_of_lt (not_le.1 h)

/-- a word that begins with `a` zeros -/
lemma hw_low (P : ℕ) (t t' θ : ℝ) (k a : ℕ) {m : ℕ} (hm : m < 2 ^ k) :
    hw P t t' (wd (a + k) m) θ = hh t (P * a) (hw P t t' (wd k m) θ) := by
  induction a with
  | zero => rw [mul_zero, hh_zero, zero_add]
  | succ a
    ih =>
    have h1 : m < 2 ^ (a + k) := hm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    rw [show a + 1 + k = (a + k) + 1 by ring, wd, hw, Nat.mod_eq_of_lt h1, ih]
    simp only [not_le.2 h1, decide_false, Bool.false_eq_true, ite_false]
    rw [hh_hh]; congr 1; ring

/-- a word that begins with `a` ones -/
lemma hw_high (P : ℕ) (t t' θ : ℝ) (k a : ℕ) {m : ℕ} (hm : m < 2 ^ k) :
    hw P t t' (wd (a + k) (2 ^ (a + k) - 2 ^ k + m)) θ =
      hh t' (P * a) (hw P t t' (wd k m) θ) :=
  by
  induction a with
  | zero => rw [mul_zero, hh_zero, zero_add, Nat.sub_self, zero_add]
  | succ a
    ih =>
    have h0 : 2 ^ k ≤ 2 ^ (a + k) := Nat.pow_le_pow_right two_pos (by omega)
    have h1 : 2 ^ (a + 1 + k) = 2 ^ (a + k) + 2 ^ (a + k) := by
      rw [show a + 1 + k = (a + k) + 1 by ring, pow_succ]; ring
    have h2 : 2 ^ (a + 1 + k) - 2 ^ k + m = (2 ^ (a + k) - 2 ^ k + m) + 2 ^ (a + k) := by
      omega
    rw [h2, show a + 1 + k = (a + k) + 1 by ring, wd, hw, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), ih]
    simp only [Nat.le_add_left, decide_true, ite_true]
    rw [hh_hh]; congr 1; ring

/-- `r` turns bring the angles of the words back -/
lemma hw_turn {c y y' : ℂ} {P : ℕ} {t t' : ℝ} {K : Set ℂ} (L : Lv c P t t' y y' K)
    (w : List Bool) : ∃ A : ℤ, ∀ θ, 2 ^ (P * w.length) * hw P t t' w θ = θ + A := by
  induction w with
  | nil => exact ⟨0, fun θ => by simp [hw]⟩
  | cons d w ih =>
    obtain ⟨A, hA⟩ := ih; obtain ⟨B, hB⟩ := en_int L d
    refine ⟨A + 2 ^ (P * w.length) * B, fun θ => ?_⟩
    have := hB (hw P t t' w θ)
    unfold en at this
    rw [List.length_cons, hw, mul_add, mul_one, pow_add, mul_assoc, this]
    push_cast; linear_combination hA θ

/-! ## 2. The angles -/

/-- the angle of the word `m` in the petal `i`, normalized to one turn -/
def Fb (P : ℕ) (t t' θ : ℝ) (i r m : ℕ) : ℝ :=
  2 ^ i * hw P t t' (wd r m) θ -
    if 2 ^ (r - 1) ≤ m then (⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋ : ℝ) else 0
/-- the angles, periodic in `m` -/
def Fa (P : ℕ) (t t' θ : ℝ) (i r : ℕ) (m : ℤ) : ℝ :=
  Fb P t t' θ i r (m % 2 ^ r).toNat + (m / 2 ^ r : ℤ)

section
variable {c y y' v v' : ℂ} {P m q : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} {x : ℕ → ℂ}

lemma fb_int (P : ℕ) (t t' θ : ℝ) (i r m : ℕ) :
    ∃ k : ℤ, Fb P t t' θ i r m = 2 ^ i * hw P t t' (wd r m) θ + k :=
  by
  unfold Fb; split_ifs
  · exact ⟨-⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋, by push_cast; ring⟩
  · exact ⟨0, by simp⟩

/-- the word of an angle -/
lemma fa_word (P : ℕ) (t t' θ : ℝ) (i r : ℕ) (m : ℤ) :
    ∃ k : ℤ, Fa P t t' θ i r m = 2 ^ i * hw P t t' (wd r (m % 2 ^ r).toNat) θ + k :=
  by
  obtain ⟨k, hk⟩ := fb_int P t t' θ i r (m % 2 ^ r).toNat
  exact ⟨k + m / 2 ^ r, by rw [Fa, hk]; push_cast; ring⟩

lemma fa_per (P : ℕ) (t t' θ : ℝ) (i r : ℕ) (m k : ℤ) :
    Fa P t t' θ i r (m + k * 2 ^ r) = Fa P t t' θ i r m + k :=
  by
  have h : (2 : ℤ) ^ r ≠ 0 := by positivity
  rw [Fa, Fa, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ h]; push_cast; ring

lemma fa_nat (P : ℕ) (t t' θ : ℝ) (i r m : ℕ) (hm : m < 2 ^ r) :
    Fa P t t' θ i r m = Fb P t t' θ i r m :=
  by
  have h0 : (m : ℤ) < 2 ^ r := by exact_mod_cast hm
  rw [Fa, Int.emod_eq_of_lt (by positivity) h0, Int.ediv_eq_zero_of_lt (by positivity) h0];
  simp

/-- `r` turns map all rays of the fan onto one -/
lemma fa_turn (L : Lv c P t t' y y' K) (θ : ℝ) (i r : ℕ) (m : ℤ) :
    ∃ k : ℤ, 2 ^ (P * r) * Fa P t t' θ i r m = 2 ^ i * θ + k :=
  by
  obtain ⟨k, hk⟩ := fa_word P t t' θ i r m
  obtain ⟨A, hA⟩ := hw_turn L (wd r (m % 2 ^ r).toNat)
  rw [wd_len] at hA
  exact
    ⟨2 ^ i * A + 2 ^ (P * r) * k, by rw [hk]; push_cast; linear_combination 2 ^ i * hA θ⟩

/-- the order of the angles in one period -/
lemma fb_lt (L : Lv c P t t' y y' K) {θ : ℝ} (hθ : θ ∈ Ioo t t') {i : ℕ} (hi : i < P)
    {r : ℕ} (hr : 0 < r) :
    (∀ m, m + 1 < 2 ^ r → Fb P t t' θ i r m < Fb P t t' θ i r (m + 1)) ∧
      Fb P t t' θ i r (2 ^ r - 1) < Fb P t t' θ i r 0 + 1 :=
  by
  obtain ⟨r, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  have q : (0 : ℝ) < 2 ^ i := by positivity
  have g1 := L.two_le_gp hi
  have g2 : gp t t' i < 1 := Lv.gp_lt i
  have e : gp t t' i = 2 ^ i * t' - 2 ^ i * t - ⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋ := rfl
  have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
  have p0 : 0 < 2 ^ r := by positivity
  have lo :
    ∀ m,
      m < 2 ^ r →
        2 ^ i * hw P t t' (wd (r + 1) m) θ ∈
          Ioo (2 ^ i * t) (2 ^ i * t + 2 ^ i * ((t' - t) / 2 ^ P)) :=
    fun m hm => by
    have := (hh_in L (hw_io L (wd r (m % 2 ^ r)) hθ)).1
    rw [wd, hw]
    simp only [not_le.2 hm, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨mul_lt_mul_of_pos_left this.1 q, ?_⟩
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left this.2 q
  have hi' :
    ∀ m,
      2 ^ r ≤ m →
        2 ^ i * hw P t t' (wd (r + 1) m) θ ∈
          Ioo (2 ^ i * t' - 2 ^ i * ((t' - t) / 2 ^ P)) (2 ^ i * t') :=
    fun m hm => by
    have := (hh_in L (hw_io L (wd r (m % 2 ^ r)) hθ)).2
    rw [wd, hw]
    simp only [hm, decide_true, ite_true]
    exact
      ⟨by rw [← mul_sub]; exact mul_lt_mul_of_pos_left this.1 q,
        mul_lt_mul_of_pos_left this.2 q⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · have h1 :=
      mul_lt_mul_of_pos_left
        (hw_next L (wd (r + 1) m) (wd (r + 1) (m + 1)) (by rw [wd_len, wd_len])
          (by rw [wd_nm _ _ hm, wd_nm _ _ (by omega)]) θ hθ θ hθ)
        q
    unfold Fb
    rw [Nat.add_sub_cancel]
    by_cases c1 : 2 ^ r ≤ m
    · rw [ite_eq_left c1, ite_eq_left (by omega)]; linarith
    · by_cases c2 : 2 ^ r ≤ m + 1
      · rw [ite_eq_right c1, ite_eq_left c2]
        have := (lo m (by omega)).2; have := (hi' (m + 1) c2).1; linarith
      · rw [ite_eq_right c1, ite_eq_right c2]; linarith
  · unfold Fb
    rw [Nat.add_sub_cancel, ite_eq_left (by omega), ite_eq_right (by omega)]
    have := (hi' (2 ^ (r + 1) - 1) (by omega)).2; have := (lo 0 p0).1; linarith

lemma fa_mono (L : Lv c P t t' y y' K) {θ : ℝ} (hθ : θ ∈ Ioo t t') {i : ℕ} (hi : i < P)
    {r : ℕ} (hr : 0 < r) : StrictMono (Fa P t t' θ i r) :=
  by
  obtain ⟨h1, h2⟩ := fb_lt L hθ hi hr
  refine strictMono_int_of_lt_succ fun m => ?_
  have p0 : (0 : ℤ) < 2 ^ r := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = m % 2 ^ r :=
    ⟨(m % 2 ^ r).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ p0.ne')⟩
  have ha' : a < 2 ^ r := by have := Int.emod_lt_of_pos m p0; rw [← ha] at this; exact_mod_cast this
  have e : m = a + (m / 2 ^ r) * 2 ^ r := by
    rw [ha]
    have := Int.emod_add_mul_ediv m (2 ^ r); linarith [mul_comm (2 ^ r : ℤ) (m / 2 ^ r)]
  rw [e, show (a : ℤ) + m / 2 ^ r * 2 ^ r + 1 = (a + 1 : ℤ) + m / 2 ^ r * 2 ^ r by ring,
    fa_per, fa_per, fa_nat _ _ _ _ _ _ _ ha']
  by_cases c1 : a + 1 < 2 ^ r
  · have := h1 a c1
    rw [show (a + 1 : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; ring, fa_nat _ _ _ _ _ _ _ c1];
    linarith
  · have e1 : a = 2 ^ r - 1 := by omega
    have e2 : (a + 1 : ℤ) = ((0 : ℕ) : ℤ) + 1 * 2 ^ r :=
      by
      have : a + 1 = 2 ^ r := by omega
      have : (a + 1 : ℤ) = 2 ^ r := by exact_mod_cast this
      rw [this]; simp
    rw [e2, fa_per, fa_nat _ _ _ _ _ _ _ (by positivity), e1]; push_cast; linarith

namespace Cx
variable (H : Cx c y y' v v' P m t t' s s' K K₂ x)
include H

/-- **The fan of the words.** -/
theorem fan (hq : m = P * q) {i r : ℕ} (hi : i < P) (hr : 0 < r)
    (hL : IsPreconnected (PBw.Lit c m)ᶜ) (hLc : IsCompact (PBw.Lit c m)) :
    ∃ z, Fan c (Il c P m K i r) (2 ^ r) (Fa P t t' (hh t (2 * P) s') i r) z :=
  by
  obtain ⟨h1, h2, h3⟩ := H.isl_conn hq hi r
  have hθ : hh t (2 * P) s' ∈ Ioo t t' := by rw [Nat.mul_comm]; exact (hh_all H.L 2 H.hs').1
  have hz :
    ∀ k : ℤ, ∃ z ∈ Il c P m K i r, Ld (Rb c) (Fa P t t' (hh t (2 * P) s') i r k) z :=
    fun k =>
    by
    obtain ⟨z, z1, z2, -⟩ := (H.word_marks hq hi (wd r (k % 2 ^ r).toNat)).1
    rw [wd_len] at z1
    obtain ⟨a, ha⟩ := fa_word P t t' (hh t (2 * P) s') i r k
    exact ⟨z, z1, by rw [ha]; exact H.dy.ld_add a z2⟩
  choose z z1 z2 using hz
  exact
    ⟨z, H.hc, h1, h2.isPreconnected, H.isl_full hq hi r hL hLc, h3, fa_mono H.L hθ hi hr,
      fun k k' => fa_per _ _ _ _ _ _ _ _, z1, z2⟩

omit H in
/-- the angle 0 -/
lemma fa_zero (i r : ℕ) :
    Fa P t t' (hh t (2 * P) s') i r 0 = 2 ^ i * hh t (P * (r + 1 + 1)) s' :=
  by
  have h1 := fa_nat P t t' (hh t (2 * P) s') i r 0 (by positivity)
  have h2 := hw_low P t t' (hh t (2 * P) s') 0 r (m := 0) (by norm_num)
  rw [Nat.cast_zero] at h1
  rw [h1, Fb, ite_eq_right (Nat.not_le.2 (by positivity)), sub_zero,
    show wd r 0 = wd (r + 0) 0 from rfl, h2, wd, hw, hh_hh]
  congr 2; ring

/-- the angle 7 is that of a word that begins with `r - 3` zeros -/
lemma fa_low (i : ℕ) {r : ℕ} (hr : 4 ≤ r) :
    ∃ ρ ∈ Ioo t t', Fa P t t' (hh t (2 * P) s') i r 7 = 2 ^ i * hh t (P * (r - 3)) ρ :=
  by
  have hθ : hh t (2 * P) s' ∈ Ioo t t' := by rw [Nat.mul_comm]; exact (hh_all H.L 2 H.hs').1
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 + 3 := ⟨r - 4, by omega⟩
  have h8 : 8 ≤ 2 ^ (a + 1 + 3 - 1) :=
    by
    rw [show a + 1 + 3 - 1 = a + 3 by omega, pow_add]; have : 0 < 2 ^ a := by positivity
    omega
  have h9 : 2 ^ (a + 1 + 3 - 1) ≤ 2 ^ (a + 1 + 3) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨hw P t t' (wd 3 7) (hh t (2 * P) s'), hw_io H.L _ hθ, ?_⟩
  have h1 := fa_nat P t t' (hh t (2 * P) s') i (a + 1 + 3) 7 (by omega)
  rw [Nat.cast_ofNat] at h1
  rw [h1, Fb, ite_eq_right (by omega), sub_zero, hw_low _ _ _ _ 3 (a + 1) (by norm_num),
    Nat.add_sub_cancel]

/-- the angle `2^r - 7` is that of a word that begins with `r - 3` ones -/
lemma fa_high (i : ℕ) {r : ℕ} (hr : 4 ≤ r) :
    ∃ ρ ∈ Ioo t t',
      Fa P t t' (hh t (2 * P) s') i r (2 ^ r - 7) =
        2 ^ i * hh t' (P * (r - 3)) ρ - ⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋ :=
  by
  have hθ : hh t (2 * P) s' ∈ Ioo t t' := by rw [Nat.mul_comm]; exact (hh_all H.L 2 H.hs').1
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 + 3 := ⟨r - 4, by omega⟩
  have h8 : 8 ≤ 2 ^ (a + 1 + 3 - 1) :=
    by
    rw [show a + 1 + 3 - 1 = a + 3 by omega, pow_add]; have : 0 < 2 ^ a := by positivity
    omega
  have h9 : 2 ^ (a + 1 + 3) = 2 ^ (a + 1 + 3 - 1) + 2 ^ (a + 1 + 3 - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1
  refine ⟨hw P t t' (wd 3 1) (hh t (2 * P) s'), hw_io H.L _ hθ, ?_⟩
  have e : ((2 : ℤ) ^ (a + 1 + 3) - 7) = ((2 ^ (a + 1 + 3) - 2 ^ 3 + 1 : ℕ) : ℤ) :=
    by
    have h10 : 2 ^ (a + 1 + 3) - 2 ^ 3 + 1 + 7 = 2 ^ (a + 1 + 3) := by omega
    have : ((2 ^ (a + 1 + 3) - 2 ^ 3 + 1 : ℕ) : ℤ) + 7 = 2 ^ (a + 1 + 3) := by
      exact_mod_cast h10
    linarith
  rw [e, fa_nat _ _ _ _ _ _ _ (by omega), Fb, ite_eq_left (by omega),
    hw_high _ _ _ _ 3 (a + 1) (by norm_num), Nat.add_sub_cancel]
end Cx
end

end MLC.Wv
