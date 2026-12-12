/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.Iv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# C-B5 certificate: real semantics of the interval core `Iv`

Soundness of every operation of `QStab/Stage2/Cont/Cert/Iv.lean` (computational, W4) for the *weak*
membership `Iv.mem I x :↔ (I.ok = true → I.lo/S ≤ x ≤ I.hi/S)`
(design `scratch/cb5/DESIGN.md` §0; interface `scratch/cb5/W5_SPEC.lean`).

* `Iv.mem` and one lemma per operation: `mem_pt`, `mem_cst`, `mem_bad`, `mem_one`, `mem_add`,
`mem_sub`,
  `mem_neg`, `mem_dbl`, `mem_mul`, `mem_sq`, `mem_inv`, `mem_sqrt`, `mem_divNat`, `mem_mulNat`,
  `mem_meet`,
  `mem_hullUp`, `mem_hullDn`, `mem_cube`, `mem_pow5`;
* the decision lemmas `pos_of_posB`, `neg_of_negB`, `nonneg_of_nonnegB`.

Rounding facts: `fdN`/`fdS` round down and `cdN`/`cdS` round up (`fdN_mul_le`, `le_cdN_mul`); the
validated
square roots satisfy `sqrtLoN n ^ 2 ≤ n S ≤ sqrtHiN n ^ 2` (`sqrtLoN_mul_self_le`,
`le_sqrtHiN_mul_self`).

This file contains no `sorry`.
-/

@[expose] public section

namespace QStab.Cont.Cert

open Iv

/-! ## Real semantics -/

/-- Real semantics (weak): if valid, `lo/S ≤ x ≤ hi/S`. -/
def Iv.mem (I : Iv) (x : ℝ) : Prop :=
  I.ok = true → (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

theorem S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

theorem S_nat_pos : 0 < S := by unfold S; norm_num

/-! ## `Int` helpers -/

theorem ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ile, Int.negSucc_eq] <;> omega

theorem ilt_iff (a b : Int) : ilt a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [ilt, Int.negSucc_eq] <;> omega

theorem imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by simp [(ile_iff a b).mpr h'] at h
    simp [min_def, this]
  · have : a ≤ b := (ile_iff a b).mp h
    simp [this]

theorem imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by simp [(ile_iff a b).mpr h'] at h
    simp [max_def, this]
  · have : a ≤ b := (ile_iff a b).mp h
    simp [this]

theorem fdN_mul_le (x : Int) {d : Nat} (hd : 0 < d) : fdN x d * (d : Int) ≤ x := by
  cases x with
  | ofNat n =>
    change ((n / d : Nat) : Int) * (d : Int) ≤ (n : Int)
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    change Int.negSucc (n / d) * (d : Int) ≤ Int.negSucc n
    rw [Int.negSucc_eq, Int.negSucc_eq]
    have h := Nat.lt_div_mul_add (a := n) hd
    have h' : (n : Int) + 1 ≤ ((n / d : Nat) : Int) * d + d := by exact_mod_cast h
    nlinarith

theorem le_cdN_mul (x : Int) {d : Nat} (hd : 0 < d) : x ≤ cdN x d * (d : Int) := by
  cases x with
  | ofNat n =>
    change (n : Int) ≤ (((n + (d - 1)) / d : Nat) : Int) * (d : Int)
    have h := Nat.lt_div_mul_add (a := n + (d - 1)) hd
    have h3 : n ≤ (n + (d - 1)) / d * d := by omega
    exact_mod_cast h3
  | negSucc n =>
    change Int.negSucc n ≤ Int.negOfNat ((n + 1) / d) * (d : Int)
    rw [Int.negSucc_eq, Int.negOfNat_eq]
    have h := Nat.div_mul_le_self (n + 1) d
    have h' : (((n + 1) / d : Nat) : Int) * d ≤ (n : Int) + 1 := by exact_mod_cast h
    simp only [Int.ofNat_eq_natCast]
    nlinarith

theorem fdS_eq (x : Int) : fdS x = fdN x S := by
  cases x <;> rfl

theorem cdS_eq (x : Int) : cdS x = cdN x S := by
  cases x <;> rfl

/-- `⌊x/d⌋ ≤ x/d` in `ℝ`. -/
theorem fdN_le_div (x : Int) {d : Nat} (hd : 0 < d) : ((fdN x d : Int) : ℝ) ≤ (x : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast fdN_mul_le x hd

/-- `x/d ≤ ⌈x/d⌉` in `ℝ`. -/
theorem div_le_cdN (x : Int) {d : Nat} (hd : 0 < d) : (x : ℝ) / d ≤ ((cdN x d : Int) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  exact_mod_cast le_cdN_mul x hd

theorem fdS_le_div (x : Int) : ((fdS x : Int) : ℝ) ≤ (x : ℝ) / S := by
  rw [fdS_eq]; exact fdN_le_div x S_nat_pos

theorem div_le_cdS (x : Int) : (x : ℝ) / S ≤ ((cdS x : Int) : ℝ) := by
  rw [cdS_eq]; exact div_le_cdN x S_nat_pos

/-- Lower rounding step: if `q ≤ m/S` (`q = fdS m`) and `m/S² ≤ r`, then `q/S ≤ r`. -/
theorem fdS_div_le {m : Int} {r : ℝ} (h : (m : ℝ) / S / S ≤ r) :
    ((fdS m : Int) : ℝ) / S ≤ r :=
  (div_le_div_of_nonneg_right (fdS_le_div m) S_pos.le).trans h

/-- Upper rounding step: if `r ≤ m/S²`, then `r ≤ cdS m / S`. -/
theorem le_cdS_div {m : Int} {r : ℝ} (h : r ≤ (m : ℝ) / S / S) :
    r ≤ ((cdS m : Int) : ℝ) / S :=
  h.trans (div_le_div_of_nonneg_right (div_le_cdS m) S_pos.le)

/-- Corner bounds for a product of real intervals. -/
theorem mul_mem_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hax, hxb⟩ := hx
  obtain ⟨hcy, hyd⟩ := hy
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hax hy0
      rcases le_total 0 a with ha0 | ha0
      · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hcy ha0
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hyd ha0
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (h2.trans h1))
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hxb hy0
      rcases le_total 0 b with hb0 | hb0
      · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hcy hb0
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hyd hb0
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (h2.trans h1))
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hxb hy0
      rcases le_total 0 b with hb0 | hb0
      · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hyd hb0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hcy hb0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hax hy0
      rcases le_total 0 a with ha0 | ha0
      · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hyd ha0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hcy ha0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

/-! ## Validated square roots -/

/-- Validation of the lower root for an arbitrary proposed root `r` (never unfolds `isqrt`). -/
theorem cond_lo_mul_self_le (N r : Nat) :
    cond (Nat.ble (Nat.mul r r) N) r 0 * cond (Nat.ble (Nat.mul r r) N) r 0 ≤ N := by
  cases h : Nat.ble (Nat.mul r r) N
  · simp
  · simpa using Nat.le_of_ble_eq_true h

/-- Validation of the upper root for an arbitrary proposed root `r` (never unfolds `isqrt`). -/
theorem le_cond_hi_mul_self (N r : Nat) :
    N ≤ cond (Nat.ble N (Nat.mul r r)) r
          (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N)) *
        cond (Nat.ble N (Nat.mul r r)) r
          (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N)) := by
  cases h1 : Nat.ble N (Nat.mul r r)
  · cases h2 : Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))
    · simp only [Bool.cond_false]
      change N ≤ (N + 1) * (N + 1)
      nlinarith
    · simpa using Nat.le_of_ble_eq_true h2
  · simpa using Nat.le_of_ble_eq_true h1

theorem sqrtLoN_mul_self_le (n : Nat) : sqrtLoN n * sqrtLoN n ≤ n * S :=
  cond_lo_mul_self_le (Nat.mul n S) (isqrt (Nat.mul n S))

theorem le_sqrtHiN_mul_self (n : Nat) : n * S ≤ sqrtHiN n * sqrtHiN n :=
  le_cond_hi_mul_self (Nat.mul n S) (isqrt (Nat.mul n S))

/-! ## One lemma per operation -/

theorem Iv.mem_pt (n : ℕ) : (pt n).mem ((n : ℝ) / (S : ℝ)) := by
  intro _
  simp [pt]

theorem Iv.mem_cst {lo hi : ℤ} {x : ℝ} (h1 : (lo : ℝ) / (S : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ) / (S : ℝ)) :
    (cst lo hi).mem x :=
  fun _ => ⟨h1, h2⟩

theorem Iv.mem_bad (x : ℝ) : bad.mem x := by
  intro h
  simp [bad] at h

theorem Iv.mem_one : one.mem 1 := by
  have h := Iv.mem_pt S
  rwa [div_self S_pos.ne'] at h

theorem Iv.mem_add {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (add a b).mem (x + y) := by
  intro hok
  simp only [add, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := ha hok.1
  obtain ⟨h3, h4⟩ := hb hok.2
  simp only [add, Int.add_def, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_sub {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (sub a b).mem (x - y) := by
  intro hok
  simp only [sub, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := ha hok.1
  obtain ⟨h3, h4⟩ := hb hok.2
  have e1 : Int.sub a.lo b.hi = a.lo - b.hi := rfl
  have e2 : Int.sub a.hi b.lo = a.hi - b.lo := rfl
  simp only [sub, e1, e2, Int.cast_sub, sub_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_neg {a : Iv} {x : ℝ} (ha : a.mem x) : (neg a).mem (-x) := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  have e1 : Int.neg a.hi = -a.hi := rfl
  have e2 : Int.neg a.lo = -a.lo := rfl
  simp only [neg, e1, e2, Int.cast_neg, neg_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_dbl {a : Iv} {x : ℝ} (ha : a.mem x) : (dbl a).mem (2 * x) := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  simp only [dbl, Int.add_def, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

/-- Scaled form of membership: `lo ≤ x S ≤ hi`. -/
theorem Iv.scaled {a : Iv} {x : ℝ} (ha : a.mem x) (hok : a.ok = true) :
    (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ) := by
  obtain ⟨h1, h2⟩ := ha hok
  exact ⟨(div_le_iff₀ S_pos).mp h1, (le_div_iff₀ S_pos).mp h2⟩

theorem Iv.mem_mul {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (mul a b).mem (x * y) := by
  intro hok
  simp only [mul, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := Iv.scaled ha hok.1
  obtain ⟨h3, h4⟩ := Iv.scaled hb hok.2
  obtain ⟨hc1, hc2⟩ := mul_mem_corners ⟨h1, h2⟩ ⟨h3, h4⟩
  have hS := S_pos
  have hxy : x * S * (y * S) / S / S = x * y := by field_simp
  simp only [mul, Int.mul_def, imin_eq, imax_eq]
  constructor
  · apply fdS_div_le
    push_cast
    rw [← hxy]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc1 hS.le) hS.le
  · apply le_cdS_div
    push_cast
    rw [← hxy]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc2 hS.le) hS.le

theorem Iv.mem_sq {a : Iv} {x : ℝ} (ha : a.mem x) : (sq a).mem (x ^ 2) := by
  have hS := S_pos
  have hx2 : x ^ 2 = x * S * (x * S) / S / S := by field_simp
  unfold sq
  simp only [Int.mul_def]
  cases h1 : ile 0 a.lo
  · cases h2 : ile a.hi 0
    · -- `lo < 0 < hi`
      intro hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      simp only [Bool.cond_false]
      constructor
      · simp only [Int.cast_zero, zero_div]; positivity
      · apply le_cdS_div
        rw [imax_eq, hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        rcases le_total 0 (x * S) with h0 | h0
        · exact le_max_of_le_right (by nlinarith)
        · exact le_max_of_le_left (by nlinarith)
    · -- `hi ≤ 0`
      intro hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      have hhi : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (ile_iff a.hi 0).mp h2
      simp only [Bool.cond_false, Bool.cond_true]
      constructor
      · apply fdS_div_le
        rw [hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        nlinarith
      · apply le_cdS_div
        rw [hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        nlinarith
  · -- `0 ≤ lo`
    intro hok
    obtain ⟨hl, hh⟩ := Iv.scaled ha hok
    have hlo : (0 : ℝ) ≤ a.lo := by exact_mod_cast (ile_iff 0 a.lo).mp h1
    simp only [Bool.cond_true]
    constructor
    · apply fdS_div_le
      rw [hx2]
      apply div_le_div_of_nonneg_right _ hS.le
      apply div_le_div_of_nonneg_right _ hS.le
      push_cast
      nlinarith
    · apply le_cdS_div
      rw [hx2]
      apply div_le_div_of_nonneg_right _ hS.le
      apply div_le_div_of_nonneg_right _ hS.le
      push_cast
      nlinarith

theorem Iv.mem_inv {a : Iv} {x : ℝ} (ha : a.mem x) : (inv a).mem x⁻¹ := by
  rcases a with ⟨lo, hi, ok⟩
  have hS := S_pos
  rcases lo with (_ | n) | n
  · exact Iv.mem_bad _
  · rcases hi with (_ | m) | m
    · exact Iv.mem_bad _
    · intro hok
      change ok = true at hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      change ((Int.ofNat (n + 1) : Int) : ℝ) ≤ x * S at hl
      change x * S ≤ ((Int.ofNat (m + 1) : Int) : ℝ) at hh
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hl hh
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast at hl hh
      have hxS : 0 < x * S := lt_of_lt_of_le hn hl
      have hx : 0 < x := lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hxS) hS.le
      change ((Int.ofNat (S2 / (m + 1)) : Int) : ℝ) / S ≤ x⁻¹ ∧
        x⁻¹ ≤ ((Int.ofNat ((S2 + n) / (n + 1)) : Int) : ℝ) / S
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hS2 : ((S2 : ℕ) : ℝ) = (S : ℝ) * S := by unfold S2 S; norm_num
      constructor
      · -- `⌊S²/(m+1)⌋ / S ≤ S²/((m+1) S) = S/(m+1) ≤ x⁻¹`
        have h1 : ((S2 / (m + 1) : ℕ) : ℝ) ≤ (S2 : ℝ) / ((m : ℝ) + 1) := by
          have := Nat.cast_div_le (m := S2) (n := m + 1) (α := ℝ)
          simpa using this
        rw [div_le_iff₀ hS]
        calc ((S2 / (m + 1) : ℕ) : ℝ) ≤ (S2 : ℝ) / ((m : ℝ) + 1) := h1
          _ = S * S / ((m : ℝ) + 1) := by rw [hS2]
          _ ≤ x⁻¹ * S := by
            rw [div_le_iff₀ hm]
            have : x⁻¹ * S * ((m : ℝ) + 1) ≥ x⁻¹ * S * (x * S) :=
              mul_le_mul_of_nonneg_left hh (by positivity)
            have hxx : x⁻¹ * S * (x * S) = S * S := by field_simp
            linarith
      · -- `x⁻¹ ≤ S/(n+1) = S²/((n+1) S) ≤ ⌈S²/(n+1)⌉ / S`
        have hq := Nat.lt_div_mul_add (a := S2 + n) (b := n + 1) (by omega)
        have hq' : S2 ≤ (S2 + n) / (n + 1) * (n + 1) := by omega
        have hq'' : (S2 : ℝ) ≤ (((S2 + n) / (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) := by
          exact_mod_cast hq'
        rw [le_div_iff₀ hS]
        have hxx : x⁻¹ * S * (x * S) = S * S := by field_simp
        have h3 : x⁻¹ * S * ((n : ℝ) + 1) ≤ x⁻¹ * S * (x * S) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        rw [hS2] at hq''
        nlinarith
    · exact Iv.mem_bad _
  · exact Iv.mem_bad _

theorem Iv.mem_sqrt {a : Iv} {x : ℝ} (ha : a.mem x) : (Iv.sqrt a).mem (Real.sqrt x) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨hl, hh⟩ := Iv.scaled ha hok
  have hS := S_pos
  have hr := sqrtLoN_mul_self_le a.lo.toNat
  have hR := le_sqrtHiN_mul_self a.hi.toNat
  change ((Int.ofNat (sqrtLoN a.lo.toNat) : Int) : ℝ) / S ≤ Real.sqrt x ∧
    Real.sqrt x ≤ ((Int.ofNat (sqrtHiN a.hi.toNat) : Int) : ℝ) / S
  generalize sqrtLoN a.lo.toNat = r at hr ⊢
  generalize sqrtHiN a.hi.toNat = R at hR ⊢
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  constructor
  · -- lower end
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · rw [hr0]; simp [Real.sqrt_nonneg]
    · -- then `a.lo.toNat > 0`, so `a.lo > 0`
      have hpos : 0 < a.lo.toNat := by
        rcases Nat.eq_zero_or_pos a.lo.toNat with h0 | h0
        · rw [h0, Nat.zero_mul] at hr
          have : r * r = 0 := Nat.le_zero.mp hr
          have h := mul_self_eq_zero.mp this
          omega
        · exact h0
      have hlo : (a.lo.toNat : ℤ) = a.lo := Int.toNat_of_nonneg (by omega)
      have hlo' : ((a.lo.toNat : ℕ) : ℝ) = (a.lo : ℝ) := by exact_mod_cast hlo
      have hrr : (r : ℝ) * r ≤ (a.lo.toNat : ℝ) * S := by exact_mod_cast hr
      rw [hlo'] at hrr
      have hlo0 : (0 : ℝ) < a.lo := by rw [← hlo']; exact_mod_cast hpos
      have hx0 : 0 ≤ x := by
        have h1 : 0 < x * S := lt_of_lt_of_le hlo0 hl
        exact (lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h1) hS.le).le
      rw [Real.le_sqrt (by positivity) hx0]
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h2 : (a.lo : ℝ) * S ≤ x * S * S := mul_le_mul_of_nonneg_right hl hS.le
      nlinarith
  · -- upper end
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Real.sqrt_eq_zero'.mpr hx0]; positivity
    · have hxS : 0 < x * S := mul_pos hx0 hS
      have hhi0 : (0 : ℝ) < a.hi := lt_of_lt_of_le hxS hh
      have hhi : (a.hi.toNat : ℤ) = a.hi := Int.toNat_of_nonneg (by exact_mod_cast hhi0.le)
      have hhi' : ((a.hi.toNat : ℕ) : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhi
      have hRR : (a.hi.toNat : ℝ) * S ≤ (R : ℝ) * R := by exact_mod_cast hR
      rw [hhi'] at hRR
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h2 : x * S * S ≤ (a.hi : ℝ) * S := mul_le_mul_of_nonneg_right hh hS.le
      nlinarith

theorem Iv.mem_divNat {a : Iv} {x : ℝ} (ha : a.mem x) {d : ℕ} (hd : 0 < d) :
    (divNat a d).mem (x / (d : ℝ)) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨h1, h2⟩ := ha hok
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change ((fdN a.lo d : Int) : ℝ) / S ≤ x / d ∧ x / d ≤ ((cdN a.hi d : Int) : ℝ) / S
  constructor
  · calc ((fdN a.lo d : Int) : ℝ) / S ≤ (a.lo : ℝ) / d / S :=
          div_le_div_of_nonneg_right (fdN_le_div a.lo hd) hS.le
      _ = (a.lo : ℝ) / S / d := by ring
      _ ≤ x / d := div_le_div_of_nonneg_right h1 hd'.le
  · calc x / d ≤ (a.hi : ℝ) / S / d := div_le_div_of_nonneg_right h2 hd'.le
      _ = (a.hi : ℝ) / d / S := by ring
      _ ≤ ((cdN a.hi d : Int) : ℝ) / S := div_le_div_of_nonneg_right (div_le_cdN a.hi hd) hS.le

theorem Iv.mem_mulNat {a : Iv} {x : ℝ} (ha : a.mem x) (n : ℕ) : (mulNat a n).mem (x * (n : ℝ)) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨h1, h2⟩ := ha hok
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  change ((Int.mul a.lo (Int.ofNat n) : Int) : ℝ) / S ≤ x * n ∧
    x * n ≤ ((Int.mul a.hi (Int.ofNat n) : Int) : ℝ) / S
  simp only [Int.mul_def, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  constructor
  · calc (a.lo : ℝ) * n / S = (a.lo : ℝ) / S * n := by ring
      _ ≤ x * n := mul_le_mul_of_nonneg_right h1 hn
  · calc x * n ≤ (a.hi : ℝ) / S * n := mul_le_mul_of_nonneg_right h2 hn
      _ = (a.hi : ℝ) * n / S := by ring

theorem Iv.mem_meet {a b : Iv} {x : ℝ} (ha : a.mem x) (hb : b.mem x) : (meet a b).mem x := by
  unfold meet
  cases hA : a.ok
  · simpa [hA] using hb
  · cases hB : b.ok
    · simpa [hA, hB] using ha
    · intro _
      obtain ⟨h1, h2⟩ := ha hA
      obtain ⟨h3, h4⟩ := hb hB
      simp only [Bool.cond_true, imax_eq, imin_eq, Int.cast_max, Int.cast_min]
      have hS := S_pos
      constructor
      · rw [← max_div_div_right hS.le]
        exact max_le h1 h3
      · rw [← min_div_div_right hS.le]
        exact le_min h2 h4

/-- monotone hull: `a ∋ f(l)`, `b ∋ f(h)`, `f(l) ≤ y ≤ f(h)` -/
theorem Iv.mem_hullUp {a b : Iv} {u y v : ℝ} (ha : a.mem u) (hb : b.mem v) (h1 : u ≤ y) (h2 : y ≤
  v) :
    (hullUp a b).mem y := by
  intro hok
  simp only [hullUp, Bool.and_eq_true] at hok
  exact ⟨(ha hok.1).1.trans h1, h2.trans (hb hok.2).2⟩

/-- antitone hull: `a ∋ f(l)` (the larger), `b ∋ f(h)` (the smaller), `f(h) ≤ y ≤ f(l)` -/
theorem Iv.mem_hullDn {a b : Iv} {u y v : ℝ} (ha : a.mem v) (hb : b.mem u) (h1 : u ≤ y) (h2 : y ≤
  v) :
    (hullDn a b).mem y := by
  intro hok
  simp only [hullDn, Bool.and_eq_true] at hok
  exact ⟨(hb hok.2).1.trans h1, h2.trans (ha hok.1).2⟩

theorem Iv.mem_cube {a : Iv} {x : ℝ} (ha : a.mem x) : (cube a).mem (x ^ 3) := by
  have h := Iv.mem_mul (Iv.mem_sq ha) ha
  have e : x ^ 2 * x = x ^ 3 := by ring
  rw [e] at h
  exact h

theorem Iv.mem_pow5 {a : Iv} {x : ℝ} (ha : a.mem x) : (pow5 a).mem (x ^ 5) := by
  have h := Iv.mem_mul (Iv.mem_sq (Iv.mem_sq ha)) ha
  have e : (x ^ 2) ^ 2 * x = x ^ 5 := by ring
  rw [e] at h
  exact h

theorem Iv.pos_of_posB {a : Iv} {x : ℝ} (h : posB a = true) (ha : a.mem x) : 0 < x := by
  simp only [posB, Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast (ilt_iff 0 a.lo).mp hlt
  have := (Iv.scaled ha hok).1
  have hS := S_pos
  nlinarith

theorem Iv.neg_of_negB {a : Iv} {x : ℝ} (h : negB a = true) (ha : a.mem x) : x < 0 := by
  simp only [negB, Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  have hhi : (a.hi : ℝ) < 0 := by exact_mod_cast (ilt_iff a.hi 0).mp hlt
  have := (Iv.scaled ha hok).2
  have hS := S_pos
  nlinarith

theorem Iv.nonneg_of_nonnegB {a : Iv} {x : ℝ} (h : nonnegB a = true) (ha : a.mem x) : 0 ≤ x := by
  simp only [nonnegB, Bool.and_eq_true] at h
  obtain ⟨hok, hle⟩ := h
  have hlo : (0 : ℝ) ≤ a.lo := by exact_mod_cast (ile_iff 0 a.lo).mp hle
  have := (Iv.scaled ha hok).1
  have hS := S_pos
  nlinarith

end QStab.Cont.Cert
