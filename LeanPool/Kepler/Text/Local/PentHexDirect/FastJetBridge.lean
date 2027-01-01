/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.PentHexDirect.CertSoundDirect56

/-!
# Fast Jet Bridge

Kepler.Text.Local.PentHexDirect.FastJetBridge — Shared Proof Helpers for `FastJet3/4/5Sound`.

Provides zero-duplication `SJetEqOn`, `sActiveEncl_of_eqOn`, `SI`/`SN` zero lemmas,
and `CBox6` inactive-flag preservation across `boxSplitLeft`/`boxSplitRight`/`boxPinFace`.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines
open Kepler.Nli.Engines.OxCompact (CBox6 tBox boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact


theorem fj_siAdd_zero_l (I : SI) : siAdd .zero I = I := rfl
theorem fj_siAdd_zero_r (I : SI) : siAdd I .zero = I := by cases I <;> rfl
theorem fj_siSub_zero_r (I : SI) : siSub I .zero = I := by cases I <;> rfl
theorem fj_siMul56_zero_l (I : SI) : siMul56 .zero I = .zero := rfl
theorem fj_siMul56_zero_r (I : SI) : siMul56 I .zero = .zero := by cases I <;> rfl
theorem fj_siNeg_zero : siNeg .zero = .zero := rfl

theorem fj_siAddK_eq (a b : SI) : siAddK a b = siAdd a b := siAddK_eq a b
theorem fj_siSubK_eq (a b : SI) : siSubK a b = siSub a b := siSubK_eq a b
theorem fj_siMul56K_eq (a b : SI) : siMul56K a b = siMul56 a b := siMul56K_eq a b
theorem fj_siNegK_eq (a : SI) : siNegK a = siNeg a := siNegK_eq a

theorem fj_wAbsK_zero_w (x : SI) : wAbsK 0 x = 0 := by
  cases x <;> simp [wAbsK]

theorem fj_wAbsK_mask (b : Bool) (w : Nat) (x : SI) (hw : b = false → w = 0) :
    wAbsK w (Bool.casesOn b .zero x) = wAbsK w x := by
  cases b
  · rw [hw rfl]; exact (fj_wAbsK_zero_w x).symm
  · rfl

theorem fj_wAbsK_cond (b : Bool) (w : Nat) (x : SI) (hw : b = false → w = 0) :
    Bool.casesOn b Nat.zero (wAbsK w x) = wAbsK w x := by
  cases b
  · rw [hw rfl]; exact (fj_wAbsK_zero_w x).symm
  · rfl

theorem fj_mul_w_mask (b : Bool) (w k : Nat) (hw : b = false → w = 0) :
    Nat.mul w (Bool.casesOn b Nat.zero k) = Nat.mul w k := by
  cases b
  · rw [hw rfl]; simp [Nat.mul_eq]
  · rfl

theorem fj_natCeilShift56K_zero : natCeilShift56K 0 = 0 := rfl
theorem fj_natCeilShift57K_zero : natCeilShift57K 0 = 0 := rfl

theorem fj_natCeilDiv_zero (d : Nat) : snNatCeilDiv 0 d = 0 := by
  unfold snNatCeilDiv
  cases d with
  | zero => rfl
  | succ n => simp [Nat.beq]

/-- A signed integer is clean when it avoids the negative-zero representation. -/
def snClean (x : SN) : Prop := x ≠ .neg 0

theorem fj_snAdd_zero_l {x : SN} (hx : snClean x) : snAdd snZero x = x := by
  cases x with
  | pos n => simp [snAdd, snZero, Nat.add_eq]
  | neg n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k => rfl

theorem fj_snAdd_zero_r {x : SN} (hx : snClean x) : snAdd x snZero = x := by
  cases x with
  | pos n => simp [snAdd, snZero, Nat.add_eq]
  | neg n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k => rfl

theorem fj_snSub_zero_r {x : SN} (hx : snClean x) : snSub x snZero = x := by
  cases x with
  | pos n =>
    simp only [snSub, snZero, Nat.sub_eq, Nat.sub_zero]
    rw [show Nat.ble 0 n = true from Nat.ble_eq.mpr (Nat.zero_le n)]
  | neg n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k => rfl

theorem fj_snSub_self_zero : snSub snZero snZero = snZero := rfl

theorem fj_snSub_pos_pos_clean (a b : Nat) : snClean (snSub (.pos a) (.pos b)) := by
  intro h; simp only [snSub] at h
  cases hb : Nat.ble b a with
  | false =>
    rw [hb] at h; dsimp only at h
    have hnot : ¬(b ≤ a) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
    injection h with h0; simp only [Nat.sub_eq] at h0; omega
  | true => rw [hb] at h; cases h

theorem fj_snAdd_clean {x y : SN} (hx : snClean x) (hy : snClean y) : snClean (snAdd x y) := by
  intro h
  cases x with
  | pos a =>
    cases y with
    | pos b => simp [snAdd] at h
    | neg b =>
      cases b with
      | zero => exact hy rfl
      | succ k =>
        simp only [snAdd] at h
        cases hb : Nat.ble (k + 1) a with
        | false =>
          rw [hb] at h; dsimp only at h
          have hnot : ¬(k + 1 ≤ a) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
          injection h with h0; simp only [Nat.sub_eq] at h0; omega
        | true => rw [hb] at h; cases h
  | neg a =>
    cases a with
    | zero => exact hx rfl
    | succ j =>
      cases y with
      | pos b =>
        simp only [snAdd] at h
        cases hb : Nat.ble (j + 1) b with
        | false =>
          rw [hb] at h; dsimp only at h
          have hnot : ¬(j + 1 ≤ b) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
          injection h with h0; simp only [Nat.sub_eq] at h0; omega
        | true => rw [hb] at h; cases h
      | neg b =>
        simp only [snAdd] at h; injection h with h0; simp only [Nat.add_eq] at h0; omega

theorem fj_snClean_zero : snClean snZero := fun h => by cases h
theorem fj_snClean_pos (n : Nat) : snClean (.pos n) := fun h => by cases h

private theorem fj_bool_cases_clean (b : Bool) (x y : SN) (hx : snClean x) (hy : snClean y) :
    snClean (Bool.casesOn b x y) := by
  cases b <;> assumption

private theorem fj_snClean_quad_inner (b1 b2 : Bool) (a b c e : Nat) :
    snClean (Bool.casesOn b1 (Bool.casesOn b2 (snSub (.pos a) (.pos b)) (.pos c)) (.pos e)) := by
  cases b1 <;> cases b2
  · exact fj_snSub_pos_pos_clean a b
  · exact fj_snClean_pos c
  · exact fj_snClean_pos e
  · exact fj_snClean_pos e

private theorem fj_snClean_sn_cases (s : SN) (f g : Nat → SN)
    (hf : ∀ n, snClean (f n)) (hg : ∀ n, snClean (g n)) :
    snClean (SN.casesOn s f g) := by
  cases s with
  | pos n => exact hf n
  | neg n => exact hg n

theorem fj_snClean_quadCostOne (act : Bool) (wi : Nat) (gi eii : SI) (off : Nat) :
    snClean (sQuadCostOne act wi gi eii off) :=
  fj_bool_cases_clean act _ _ fj_snClean_zero <|
    fj_snClean_sn_cases (snSub (siLoSN eii) (.pos off)) _ _
      (fun _ => fj_snClean_quad_inner _ _ _ _ _ _)
      (fun _ => fj_snClean_pos _)

/-- Integer value of `SN` (identifies `.pos 0` and `.neg 0`), for fast `DualChol` congruence. -/
def fjSnZ : SN → ℤ
  | .pos n => (n : ℤ)
  | .neg n => -(n : ℤ)

/-- Equality of the integers represented by two signed encodings. -/
def fjSnEq (x y : SN) : Prop := fjSnZ x = fjSnZ y

theorem fj_snZ_snAdd (x y : SN) : fjSnZ (snAdd x y) = fjSnZ x + fjSnZ y := by
  cases x with
  | pos a =>
    cases y with
    | pos b => simp [snAdd, fjSnZ, Nat.add_eq]
    | neg b =>
      simp only [snAdd, fjSnZ]
      cases hb : Nat.ble b a with
      | true => have h := Nat.ble_eq.mp hb; simp only [Nat.sub_eq]; omega
      | false =>
        have h : ¬(b ≤ a) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
        simp only [Nat.sub_eq]; omega
  | neg a =>
    cases y with
    | pos b =>
      simp only [snAdd, fjSnZ]
      cases hb : Nat.ble a b with
      | true => have h := Nat.ble_eq.mp hb; simp only [Nat.sub_eq]; omega
      | false =>
        have h : ¬(a ≤ b) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
        simp only [Nat.sub_eq]; omega
    | neg b => simp [snAdd, fjSnZ, Nat.add_eq]; omega

theorem fj_snZ_snSub (x y : SN) : fjSnZ (snSub x y) = fjSnZ x - fjSnZ y := by
  cases x with
  | pos a =>
    cases y with
    | pos b =>
      simp only [snSub, fjSnZ]
      cases hb : Nat.ble b a with
      | true => have h := Nat.ble_eq.mp hb; simp only [Nat.sub_eq]; omega
      | false =>
        have h : ¬(b ≤ a) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
        simp only [Nat.sub_eq]; omega
    | neg b => simp [snSub, fjSnZ, Nat.add_eq]
  | neg a =>
    cases y with
    | pos b => simp [snSub, fjSnZ, Nat.add_eq]; omega
    | neg b =>
      simp only [snSub, fjSnZ]
      cases hb : Nat.ble a b with
      | true => have h := Nat.ble_eq.mp hb; simp only [Nat.sub_eq]; omega
      | false =>
        have h : ¬(a ≤ b) := fun hle => by have := Nat.ble_eq.mpr hle; simp [hb] at this
        simp only [Nat.sub_eq]; omega

theorem fj_snZ_snMul (x y : SN) : fjSnZ (snMul x y) = fjSnZ x * fjSnZ y := by
  cases x <;> cases y <;> simp [snMul, fjSnZ, Nat.mul_eq]

theorem fj_snZ_snMulNat (x : SN) (k : Nat) : fjSnZ (snMulNat x k) = fjSnZ x * (k : ℤ) := by
  cases x <;> simp [snMulNat, fjSnZ, Nat.mul_eq]

theorem fj_snAbs_eq_natAbs (x : SN) : snAbs x = (fjSnZ x).natAbs := by
  cases x <;> simp [snAbs, fjSnZ]

theorem fj_snToPosNat?_eq (x : SN) :
    snToPosNat? x = if 0 < fjSnZ x then some (fjSnZ x).toNat else none := by
  cases x with
  | pos n =>
    simp only [snToPosNat?, fjSnZ, Nat.cast_pos, Int.toNat_natCast]
    cases n <;> simp [Nat.beq]
  | neg n =>
    simp [snToPosNat?, fjSnZ]

theorem fj_snSubPos_eq (a b : SN) : snSubPos a b = (fjSnZ a - fjSnZ b).toNat := by
  have h := fj_snZ_snSub a b
  unfold snSubPos
  cases hs : snSub a b with
  | pos n =>
    rw [hs] at h
    change n = (fjSnZ a - fjSnZ b).toNat
    change (n : ℤ) = fjSnZ a - fjSnZ b at h
    omega
  | neg n =>
    rw [hs] at h
    change 0 = (fjSnZ a - fjSnZ b).toNat
    change -(n : ℤ) = fjSnZ a - fjSnZ b at h
    omega

theorem fj_snBracketRes_eq (t lo hi : SN) :
    snBracketRes t lo hi = max (fjSnZ t - fjSnZ lo).toNat (fjSnZ hi - fjSnZ t).toNat := by
  unfold snBracketRes; dsimp only
  rw [fj_snSubPos_eq, fj_snSubPos_eq]
  cases hb : Nat.ble (fjSnZ t - fjSnZ lo).toNat (fjSnZ hi - fjSnZ t).toNat with
  | true =>
    have h := Nat.ble_eq.mp hb
    change (fjSnZ hi - fjSnZ t).toNat = _
    omega
  | false =>
    have h : ¬((fjSnZ t - fjSnZ lo).toNat ≤ (fjSnZ hi - fjSnZ t).toNat) := fun hle => by
      have := Nat.ble_eq.mpr hle; simp [hb] at this
    change (fjSnZ t - fjSnZ lo).toNat = _
    omega

private theorem fj_int_neg_div_nat (a d : Nat) (hd : 0 < d) :
    (if a % d = 0 then -(a / d : ℤ) else -((a / d : ℤ) + 1)) = (-(a : ℤ)) / (d : ℤ) := by
  have hdm : (a : ℤ) = (d : ℤ) * (a / d : ℤ) + (a % d : ℤ) := by
    have := (Nat.div_add_mod a d).symm; exact_mod_cast this
  have hlt : (a % d : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt a hd
  have hnn : (0 : ℤ) ≤ (a % d : ℤ) := by exact_mod_cast Nat.zero_le (a % d)
  have hdn : (d : ℤ) ≠ 0 := by omega
  split_ifs with h0
  · have h0z : (a % d : ℤ) = 0 := by exact_mod_cast h0
    rw [show (-(a : ℤ)) = (d : ℤ) * (-(a / d : ℤ)) by linarith]
    exact (Int.mul_ediv_cancel_left _ hdn).symm
  · have hpos : (0 : ℤ) < (a % d : ℤ) := by
      have : 0 < a % d := Nat.pos_of_ne_zero h0; exact_mod_cast this
    rw [show (-(a : ℤ)) = (d : ℤ) * (-((a / d : ℤ) + 1)) + ((d : ℤ) - (a % d : ℤ)) by linarith]
    rw [Int.mul_add_ediv_left _ _ hdn]
    have hr : ((d : ℤ) - (a % d : ℤ)) / (d : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by linarith) (by
      linarith)
    rw [hr]; omega

private theorem fj_int_pos_ceil_nat (a d : Nat) (hd : 0 < d) :
    (if a % d = 0 then (a / d : ℤ) else (a / d : ℤ) + 1) = ((a : ℤ) + ((d : ℤ) - 1)) / (d : ℤ) := by
  have hdm : (a : ℤ) = (d : ℤ) * (a / d : ℤ) + (a % d : ℤ) := by
    have := (Nat.div_add_mod a d).symm; exact_mod_cast this
  have hlt : (a % d : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt a hd
  have hnn : (0 : ℤ) ≤ (a % d : ℤ) := by exact_mod_cast Nat.zero_le (a % d)
  have hdn : (d : ℤ) ≠ 0 := by omega
  split_ifs with h0
  · have h0z : (a % d : ℤ) = 0 := by exact_mod_cast h0
    rw [show (a : ℤ) + ((d : ℤ) - 1) = (d : ℤ) * (a / d : ℤ) + ((d : ℤ) - 1) by linarith]
    rw [Int.mul_add_ediv_left _ _ hdn]
    have hr : ((d : ℤ) - 1) / (d : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hr]; omega
  · have hpos : (0 : ℤ) < (a % d : ℤ) := by
      have : 0 < a % d := Nat.pos_of_ne_zero h0; exact_mod_cast this
    rw [show (a : ℤ) + ((d : ℤ) - 1) = (d : ℤ) * ((a / d : ℤ) + 1) + ((a % d : ℤ) - 1) by linarith]
    rw [Int.mul_add_ediv_left _ _ hdn]
    have hr : ((a % d : ℤ) - 1) / (d : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    rw [hr]; omega

private theorem fj_int_neg_ceil_nat (a d : Nat) (hd : 0 < d) :
    -(a / d : ℤ) = (-(a : ℤ) + ((d : ℤ) - 1)) / (d : ℤ) := by
  have hdm : (a : ℤ) = (d : ℤ) * (a / d : ℤ) + (a % d : ℤ) := by
    have := (Nat.div_add_mod a d).symm; exact_mod_cast this
  have hlt : (a % d : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt a hd
  have hnn : (0 : ℤ) ≤ (a % d : ℤ) := by exact_mod_cast Nat.zero_le (a % d)
  have hdn : (d : ℤ) ≠ 0 := by omega
  rw [show (-(a : ℤ) + ((d : ℤ) - 1)) = (d : ℤ) * (-(a / d : ℤ)) + ((d : ℤ) - 1 - (a % d : ℤ)) by
    linarith]
  rw [Int.mul_add_ediv_left _ _ hdn]
  have hr : ((d : ℤ) - 1 - (a % d : ℤ)) / (d : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by linarith) (by
    linarith)
  rw [hr]; omega

private theorem fj_beq_zero_ite {α : Sort*} (m : Nat) (x y : α) :
    Bool.casesOn (Nat.beq m 0) x y = if m = 0 then y else x := by
  cases m <;> rfl

theorem fj_snZ_snFloorDivPos (x : SN) (d : Nat) (hd : 0 < d) :
    fjSnZ (snFloorDivPos x d) = fjSnZ x / (d : ℤ) := by
  cases x with
  | pos a => simp [snFloorDivPos, fjSnZ]; rfl
  | neg a =>
    simp only [snFloorDivPos, show a.div d = a / d from rfl, show a.mod d = a % d from rfl,
      fj_beq_zero_ite]
    have h := fj_int_neg_div_nat a d hd
    split_ifs at h ⊢ with h0 <;> simpa [fjSnZ, Nat.add_eq] using h

theorem fj_snZ_snFloorShift56 (x : SN) :
    fjSnZ (snFloorShift56 x) = fjSnZ x / (2 ^ 56 : ℤ) := by
  have h256 : 0 < (2 ^ 56 : Nat) := by norm_num
  have hq : ∀ a : Nat, a.shiftRight 56 = a / 2 ^ 56 := fun a => by
    rw [show a.shiftRight 56 = a >>> 56 from rfl, Nat.shiftRight_eq_div_pow]
  have hm : ∀ a : Nat, a.land 72057594037927935 = a % 2 ^ 56 := fun a => by
    rw [show a.land 72057594037927935 = a &&& (2 ^ 56 - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod]
  cases x with
  | pos a => simp only [snFloorShift56, fjSnZ, hq]; norm_cast
  | neg a =>
    simp only [snFloorShift56, hm, hq, fj_beq_zero_ite]
    have h := fj_int_neg_div_nat a (2 ^ 56) h256
    split_ifs at h ⊢ with h0 <;> simpa [fjSnZ, Nat.add_eq] using h

theorem fj_snZ_snFloorCeil28 (x : SN) :
    fjSnZ (snFloorCeil28 x).1 = fjSnZ x / (2 ^ 28 : ℤ) ∧
    fjSnZ (snFloorCeil28 x).2 = (fjSnZ x + (2 ^ 28 - 1 : ℤ)) / (2 ^ 28 : ℤ) := by
  have h28 : 0 < (2 ^ 28 : Nat) := by norm_num
  have hq : ∀ a : Nat, a.shiftRight 28 = a / 2 ^ 28 := fun a => by
    rw [show a.shiftRight 28 = a >>> 28 from rfl, Nat.shiftRight_eq_div_pow]
  have hm : ∀ a : Nat, a.land 268435455 = a % 2 ^ 28 := fun a => by
    rw [show a.land 268435455 = a &&& (2 ^ 28 - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod]
  cases x with
  | pos a =>
    simp only [snFloorCeil28, hm, hq, fj_beq_zero_ite]
    have hc := fj_int_pos_ceil_nat a (2 ^ 28) h28
    split_ifs at hc ⊢ with h0 <;> exact ⟨by simp [fjSnZ], by simpa [fjSnZ, Nat.add_eq] using hc⟩
  | neg a =>
    simp only [snFloorCeil28, hm, hq, fj_beq_zero_ite]
    have hd := fj_int_neg_div_nat a (2 ^ 28) h28
    have hc := fj_int_neg_ceil_nat a (2 ^ 28) h28
    split_ifs at hd ⊢ with h0 <;> exact ⟨by simpa [fjSnZ, Nat.add_eq] using hd, by simpa [fjSnZ]
      using hc⟩

theorem fj_snZ_snFloorCeil56 (x : SN) :
    fjSnZ (snFloorCeil56 x).1 = fjSnZ x / (2 ^ 56 : ℤ) ∧
    fjSnZ (snFloorCeil56 x).2 = (fjSnZ x + (2 ^ 56 - 1 : ℤ)) / (2 ^ 56 : ℤ) := by
  have h56 : 0 < (2 ^ 56 : Nat) := by norm_num
  have hq : ∀ a : Nat, a.shiftRight 56 = a / 2 ^ 56 := fun a => by
    rw [show a.shiftRight 56 = a >>> 56 from rfl, Nat.shiftRight_eq_div_pow]
  have hm : ∀ a : Nat, a.land 72057594037927935 = a % 2 ^ 56 := fun a => by
    rw [show a.land 72057594037927935 = a &&& (2 ^ 56 - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod]
  cases x with
  | pos a =>
    simp only [snFloorCeil56, hm, hq, fj_beq_zero_ite]
    have hc := fj_int_pos_ceil_nat a (2 ^ 56) h56
    split_ifs at hc ⊢ with h0 <;> exact ⟨by simp [fjSnZ], by simpa [fjSnZ, Nat.add_eq] using hc⟩
  | neg a =>
    simp only [snFloorCeil56, hm, hq, fj_beq_zero_ite]
    have hd := fj_int_neg_div_nat a (2 ^ 56) h56
    have hc := fj_int_neg_ceil_nat a (2 ^ 56) h56
    split_ifs at hd ⊢ with h0 <;> exact ⟨by simpa [fjSnZ, Nat.add_eq] using hd, by simpa [fjSnZ]
      using hc⟩

theorem fj_snZ_snSubT (a b : SN) (d : Nat) :
    fjSnZ (snSubT a b d) = (fjSnZ a * fjSnZ b * (d : ℤ)) / (2 ^ 56 : ℤ) := by
  unfold snSubT; rw [fj_snZ_snFloorShift56, fj_snZ_snMulNat, fj_snZ_snMul]

theorem fj_snZ_snZero : fjSnZ snZero = 0 := rfl

theorem fj_snFloorCeil28_zero :
    fjSnZ (snFloorCeil28 snZero).1 = 0 ∧ fjSnZ (snFloorCeil28 snZero).2 = 0 := by
  simp [fj_snZ_snFloorCeil28, fj_snZ_snZero]

theorem fj_snFloorCeil56_zero :
    fjSnZ (snFloorCeil56 snZero).1 = 0 ∧ fjSnZ (snFloorCeil56 snZero).2 = 0 := by
  simp [fj_snZ_snFloorCeil56, fj_snZ_snZero]

/-- `Bool.casesOn` congruence for `DualChol` when `snZ` values agree. -/
theorem fj_snEq_add_zero_l (x : SN) : fjSnZ (snAdd snZero x) = fjSnZ x := by
  rw [fj_snZ_snAdd, fj_snZ_snZero, zero_add]

theorem fj_snEq_add_zero_r (x : SN) : fjSnZ (snAdd x snZero) = fjSnZ x := by
  rw [fj_snZ_snAdd, fj_snZ_snZero, add_zero]

theorem fj_snEq_sub_zero_r (x : SN) : fjSnZ (snSub x snZero) = fjSnZ x := by
  rw [fj_snZ_snSub, fj_snZ_snZero, sub_zero]

theorem fj_snToPosNat?_congr {x y : SN} (h : fjSnZ x = fjSnZ y) : snToPosNat? x = snToPosNat? y :=
  by
  rw [fj_snToPosNat?_eq, fj_snToPosNat?_eq, h]

theorem fj_snAbs_congr {x y : SN} (h : fjSnZ x = fjSnZ y) : snAbs x = snAbs y := by
  rw [fj_snAbs_eq_natAbs, fj_snAbs_eq_natAbs, h]

theorem fj_snSubPos_congr {a a' b b' : SN} (ha : fjSnZ a = fjSnZ a') (hb : fjSnZ b = fjSnZ b') :
    snSubPos a b = snSubPos a' b' := by
  rw [fj_snSubPos_eq, fj_snSubPos_eq, ha, hb]

theorem fj_snBracketRes_congr {t t' l l' h h' : SN}
    (ht : fjSnZ t = fjSnZ t') (hl : fjSnZ l = fjSnZ l') (hh : fjSnZ h = fjSnZ h') :
    snBracketRes t l h = snBracketRes t' l' h' := by
  rw [fj_snBracketRes_eq, fj_snBracketRes_eq, ht, hl, hh]

theorem fj_snFloorDivPos_congr {x y : SN} {d : Nat} (hd : 0 < d) (h : fjSnZ x = fjSnZ y) :
    fjSnZ (snFloorDivPos x d) = fjSnZ (snFloorDivPos y d) := by
  rw [fj_snZ_snFloorDivPos x d hd, fj_snZ_snFloorDivPos y d hd, h]

theorem fj_snSubT_congr {a a' b b' : SN} {d : Nat} (ha : fjSnZ a = fjSnZ a') (hb : fjSnZ b = fjSnZ
  b') :
    fjSnZ (snSubT a b d) = fjSnZ (snSubT a' b' d) := by
  rw [fj_snZ_snSubT, fj_snZ_snSubT, ha, hb]

theorem fj_snFloorCeil28_congr {x y : SN} (h : fjSnZ x = fjSnZ y) :
    fjSnZ (snFloorCeil28 x).1 = fjSnZ (snFloorCeil28 y).1 ∧
    fjSnZ (snFloorCeil28 x).2 = fjSnZ (snFloorCeil28 y).2 := by
  rw [(fj_snZ_snFloorCeil28 x).1, (fj_snZ_snFloorCeil28 x).2,
      (fj_snZ_snFloorCeil28 y).1, (fj_snZ_snFloorCeil28 y).2, h]; exact ⟨rfl, rfl⟩

theorem fj_snFloorCeil56_congr {x y : SN} (h : fjSnZ x = fjSnZ y) :
    fjSnZ (snFloorCeil56 x).1 = fjSnZ (snFloorCeil56 y).1 ∧
    fjSnZ (snFloorCeil56 x).2 = fjSnZ (snFloorCeil56 y).2 := by
  rw [(fj_snZ_snFloorCeil56 x).1, (fj_snZ_snFloorCeil56 x).2,
      (fj_snZ_snFloorCeil56 y).1, (fj_snZ_snFloorCeil56 y).2, h]; exact ⟨rfl, rfl⟩

theorem fj_snSubT_zero_l (b : SN) (d : Nat) : fjSnZ (snSubT snZero b d) = 0 := by
  rw [fj_snZ_snSubT, fj_snZ_snZero]; simp

theorem fj_snSubT_zero_r (a : SN) (d : Nat) : fjSnZ (snSubT a snZero d) = 0 := by
  rw [fj_snZ_snSubT, fj_snZ_snZero]; simp

theorem fj_snZ_snAdd_congr {a a' b b' : SN} (ha : fjSnZ a = fjSnZ a') (hb : fjSnZ b = fjSnZ b') :
    fjSnZ (snAdd a b) = fjSnZ (snAdd a' b') := by
  rw [fj_snZ_snAdd, fj_snZ_snAdd, ha, hb]

theorem fj_snZ_snSub_congr {a a' b b' : SN} (ha : fjSnZ a = fjSnZ a') (hb : fjSnZ b = fjSnZ b') :
    fjSnZ (snSub a b) = fjSnZ (snSub a' b') := by
  rw [fj_snZ_snSub, fj_snZ_snSub, ha, hb]

theorem fj_bool_casesOn_ite {α : Sort*} (c : Bool) (a b : α) :
    Bool.casesOn c a b = if c then b else a := by
  cases c <;> rfl

theorem fj_option_casesOn_match {α : Type*} {β : Sort*} (o : Option α) (n : β) (s : α → β) :
    Option.casesOn o n s = match o with | none => n | some x => s x := by
  cases o <;> rfl

/-- `box.w.get i = 0` follows from `box.a.get i = false` for `box = mkSBox56 cur`. -/
theorem fj_w_zero_of_a_false (cur : CBox6) (i : Fin 6)
    (ha : (mkSBox56 cur).a.get i = false) : (mkSBox56 cur).w.get i = 0 := by
  have hd : (mkSBox56 cur).a.get i = decide (0 < (mkSBox56 cur).w.get i) := by
    fin_cases i <;> rfl
  rw [hd] at ha
  exact Nat.eq_zero_of_not_pos (of_decide_eq_false ha)

/-- Equality of two `SJet56` values on all active coordinates of `a`. -/
structure SJetEqOn (a : SBoxA) (X Y : SJet56) : Prop where
  val : X.val = Y.val
  grad : ∀ i : Fin 6, a.get i = true → X.getG i = Y.getG i
  hess : ∀ i j : Fin 6, a.get i = true → a.get j = true → X.getE i j = Y.getE i j

theorem sMulFullHK_get_active (a : SBoxA) (VA VB : SI) (PA PB : SVec6) (ae be : SHess6)
    {i j : Fin 6} (hi : a.get i = true) (hj : a.get j = true) :
    (sMulFullHK a VA VB PA PB ae be).get i j =
      if j.val ≤ i.val then
        sMulE56K VA VB (ae.get i j) (be.get i j) (PA.get i) (PA.get j) (PB.get i) (PB.get j)
      else
        sMulE56K VA VB (ae.get j i) (be.get j i) (PA.get j) (PA.get i) (PB.get j) (PB.get i) := by
  rw [sMulFullHK_eq, V2Sound.sMulFullH_get _ _ _ _ _ _ _ hi hj]
  simp only [sMulE56K_eq]

theorem sUnaryFullHK_get_active (a : SBoxA) (uFb : SI) (S PA : SVec6) (e : SHess6)
    {i j : Fin 6} (hi : a.get i = true) (hj : a.get j = true) :
    (sUnaryFullHK a uFb S PA e).get i j =
      if j.val ≤ i.val then sUEH56K uFb (e.get i j) (PA.get i) (S.get j)
      else sUEH56K uFb (e.get j i) (PA.get j) (S.get i) := by
  rw [sUnaryFullHK_eq, V2Sound.sUnaryFullH_get _ _ _ _ _ hi hj]
  simp only [sUEH56K_eq]

theorem sActiveEncl_of_eqOn {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {X Y : SJet56}
    (hfull : ∃ v g e, X = .full v g e)
    (hrows : ∀ v g e, X = .full v g e →
      (box.a.a3 = true → e.r3.isSome = true) ∧
      (box.a.a4 = true → e.r4.isSome = true) ∧
      (box.a.a5 = true → e.r5.isSome = true))
    (heq : SJetEqOn box.a X Y)
    (hY : V2Sound.SActiveEncl box b f Y) :
    V2Sound.SActiveEncl box b f X where
  diff2 := hY.diff2
  v_mem := heq.val ▸ hY.v_mem
  g_mem := fun i hi => heq.grad i hi ▸ hY.g_mem i hi
  e_mem := fun i j hi hj ξ hξ => heq.hess i j hi hj ▸ hY.e_mem i j hi hj ξ hξ
  const_ok := fun _ h => by rcases hfull with ⟨_, _, _, hX⟩; rw [hX] at h; cases h
  lin_ok := fun _ _ h => by rcases hfull with ⟨_, _, _, hX⟩; rw [hX] at h; cases h
  hess_rows := hrows

theorem fj_packQRUpNat56_eq_zero_iff (q : OxI.QR) :
    packQRUpNat56K q = 0 ↔ V2Sound.qrToQ q ≤ 0 := by
  cases q with | mk n d =>
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp [packQRUpNat56K, V2Sound.qrToQ]
    | succ m' =>
      have hposQ : (0 : ℚ) < V2Sound.qrToQ ⟨Int.ofNat (m' + 1), d⟩ := by
        change (0 : ℚ) < ((m' + 1 : Nat) : ℚ) / ((d : ℚ) + 1)
        exact div_pos (by exact_mod_cast Nat.succ_pos m') (by positivity)
      constructor
      · intro h0
        have hsh : 1 ≤ Nat.shiftLeft (m' + 1) 56 := by
          rw [show (m' + 1).shiftLeft 56 = (m' + 1) <<< 56 from rfl, Nat.shiftLeft_eq]
          exact Nat.mul_pos (Nat.succ_pos m') (Nat.pow_pos (by decide : 0 < 2))
        cases d with
        | zero =>
          change Nat.shiftLeft (m' + 1) 56 = 0 at h0
          omega
        | succ d' =>
          change (Nat.shiftLeft (m' + 1) 56 + (d' + 2) - 1) / (d' + 2) = 0 at h0
          have := Nat.div_pos (by omega : d' + 2 ≤ Nat.shiftLeft (m' + 1) 56 + (d' + 2) - 1) (by
            omega : 0 < d' + 2)
          omega
      · intro hle; linarith
  | negSucc m =>
    have hneg : V2Sound.qrToQ ⟨Int.negSucc m, d⟩ ≤ 0 := by
      unfold V2Sound.qrToQ
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast Int.le_of_lt (Int.negSucc_lt_zero m))
        (by positivity)
    exact ⟨fun _ => hneg, fun _ => rfl⟩

private theorem fj_nat_div_ceil_eq {n1 d1 n2 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (heq : n1 * d2 = n2 * d1) :
    n1 / d1 = n2 / d2 ∧ (n1 % d1 = 0 ↔ n2 % d2 = 0) := by
  have hq : n1 / d1 = n2 / d2 := by
    have h1 := Nat.div_add_mod n1 d1
    have h2 := Nat.div_add_mod n2 d2
    have hr1 := Nat.mod_lt n1 hd1
    have hr2 := Nat.mod_lt n2 hd2
    have hmul : (n1 / d1) * (d1 * d2) + (n1 % d1) * d2 = (n2 / d2) * (d1 * d2) + (n2 % d2) * d1 :=
      by
      calc (n1 / d1) * (d1 * d2) + (n1 % d1) * d2
          = (d1 * (n1 / d1) + n1 % d1) * d2 := by ring
        _ = n1 * d2 := by rw [h1]
        _ = n2 * d1 := heq
        _ = (d2 * (n2 / d2) + n2 % d2) * d1 := by rw [h2]
        _ = (n2 / d2) * (d1 * d2) + (n2 % d2) * d1 := by ring
    have h1l : (n1 % d1) * d2 < d1 * d2 := Nat.mul_lt_mul_of_pos_right hr1 hd2
    have h2l : (n2 % d2) * d1 < d1 * d2 := by
      rw [Nat.mul_comm d1 d2]; exact Nat.mul_lt_mul_of_pos_right hr2 hd1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (n1 / d1 + 1) * (d1 * d2) ≤ (n2 / d2) * (d1 * d2) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (n2 / d2 + 1) * (d1 * d2) ≤ (n1 / d1) * (d1 * d2) := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine ⟨hq, ?_⟩
  have h1 := Nat.div_add_mod n1 d1
  have h2 := Nat.div_add_mod n2 d2
  have hmul : (n1 % d1) * d2 = (n2 % d2) * d1 := by
    have : (n1 / d1) * (d1 * d2) + (n1 % d1) * d2 = (n2 / d2) * (d1 * d2) + (n2 % d2) * d1 := by
      calc (n1 / d1) * (d1 * d2) + (n1 % d1) * d2
          = (d1 * (n1 / d1) + n1 % d1) * d2 := by ring
        _ = n1 * d2 := by rw [h1]
        _ = n2 * d1 := heq
        _ = (d2 * (n2 / d2) + n2 % d2) * d1 := by rw [h2]
        _ = (n2 / d2) * (d1 * d2) + (n2 % d2) * d1 := by ring
    rw [hq] at this; omega
  constructor
  · intro h0
    rw [h0, Nat.zero_mul] at hmul
    exact (Nat.mul_eq_zero.mp hmul.symm).resolve_right (Nat.ne_of_gt hd1)
  · intro h0
    rw [h0, Nat.zero_mul] at hmul
    exact (Nat.mul_eq_zero.mp hmul).resolve_right (Nat.ne_of_gt hd2)

private theorem fj_packQRPosK_congr {n1 d1 n2 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (heq : n1 * d2 = n2 * d1) : packQRPosK n1 d1 = packQRPosK n2 d2 := by
  obtain ⟨hq, hm⟩ := fj_nat_div_ceil_eq hd1 hd2 heq
  unfold packQRPosK
  simp only [show n1.div d1 = n1 / d1 from rfl, show n2.div d2 = n2 / d2 from rfl,
    show n1.mod d1 = n1 % d1 from rfl, show n2.mod d2 = n2 % d2 from rfl, fj_beq_zero_ite, hq]
  congr 1; by_cases h1 : n1 % d1 = 0
  · have h2 := hm.mp h1; simp [h1, h2]
  · have h2 : n2 % d2 ≠ 0 := fun h => h1 (hm.mpr h); simp [h1, h2]

private theorem fj_packQRNegK_congr {n1 d1 n2 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (heq : n1 * d2 = n2 * d1) : packQRNegK n1 d1 = packQRNegK n2 d2 := by
  obtain ⟨hq, hm⟩ := fj_nat_div_ceil_eq hd1 hd2 heq
  unfold packQRNegK
  simp only [show n1.div d1 = n1 / d1 from rfl, show n2.div d2 = n2 / d2 from rfl,
    show n1.mod d1 = n1 % d1 from rfl, show n2.mod d2 = n2 % d2 from rfl, fj_beq_zero_ite, hq]
  congr 1; by_cases h1 : n1 % d1 = 0
  · have h2 := hm.mp h1; simp [h1, h2]
  · have h2 : n2 % d2 ≠ 0 := fun h => h1 (hm.mpr h); simp [h1, h2]

theorem fj_siPackQR56K_congr {q1 q2 : OxI.QR} (h : V2Sound.qrToQ q1 = V2Sound.qrToQ q2) :
    siPackQR56K q1 = siPackQR56K q2 := by
  cases q1 with | mk n1 d1 =>
  cases q2 with | mk n2 d2 =>
  have hmulQ : n1 * ((d2 : ℤ) + 1) = n2 * ((d1 : ℤ) + 1) := by
    unfold V2Sound.qrToQ at h
    have hd1p : (d1 : ℚ) + 1 ≠ 0 := by positivity
    have hd2p : (d2 : ℚ) + 1 ≠ 0 := by positivity
    have : (n1 : ℚ) * ((d2 : ℚ) + 1) = (n2 : ℚ) * ((d1 : ℚ) + 1) := (div_eq_div_iff hd1p hd2p).mp h
    exact_mod_cast this
  have hpos_eq : ∀ (a : Nat), packQRPosK a 1 = .pos a a := fun a => by
    unfold packQRPosK; simp [show a.div 1 = a / 1 from rfl, show a.mod 1 = a % 1 from rfl,
      Nat.div_one, Nat.mod_one]
  have hneg_eq : ∀ (a : Nat), packQRNegK a 1 = .neg a a := fun a => by
    unfold packQRNegK; simp [show a.div 1 = a / 1 from rfl, show a.mod 1 = a % 1 from rfl,
      Nat.div_one, Nat.mod_one]
  have hsh : ∀ a : Nat, a.shiftLeft 56 = a * 2 ^ 56 := fun a => by
    rw [show a.shiftLeft 56 = a <<< 56 from rfl, Nat.shiftLeft_eq]
  cases n1 with
  | ofNat m1 =>
    cases n2 with
    | ofNat m2 =>
      have hm : m1 * (d2 + 1) = m2 * (d1 + 1) := by
        have h' : (m1 : ℤ) * (d2 + 1 : ℤ) = (m2 : ℤ) * (d1 + 1 : ℤ) := by simpa using hmulQ
        exact_mod_cast h'
      cases m1 with
      | zero =>
        have hm2 : m2 = 0 := by
          have : m2 * (d1 + 1) = 0 := by simpa using hm.symm
          exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.succ_ne_zero d1)
        subst hm2; rfl
      | succ m1' =>
        cases m2 with
        | zero =>
          have : (m1' + 1) * (d2 + 1) = 0 := by simp at hm
          exact absurd this (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos m1') (Nat.succ_pos d2)))
        | succ m2' =>
          have hsh_eq : (m1' + 1).shiftLeft 56 * (d2 + 1) = (m2' + 1).shiftLeft 56 * (d1 + 1) := by
            rw [hsh, hsh]
            calc
              (m1' + 1) * 2 ^ 56 * (d2 + 1) = ((m1' + 1) * (d2 + 1)) * 2 ^ 56 := by ring
              _ = ((m2' + 1) * (d1 + 1)) * 2 ^ 56 := by rw [hm]
              _ = (m2' + 1) * 2 ^ 56 * (d1 + 1) := by ring
          have hc := fj_packQRPosK_congr (Nat.succ_pos d1) (Nat.succ_pos d2) hsh_eq
          have h1 : siPackQR56K ⟨Int.ofNat (m1' + 1), d1⟩ = packQRPosK ((m1' + 1).shiftLeft 56) (d1
            + 1) := by
            cases d1 with | zero => exact (hpos_eq _).symm | succ _ => rfl
          have h2 : siPackQR56K ⟨Int.ofNat (m2' + 1), d2⟩ = packQRPosK ((m2' + 1).shiftLeft 56) (d2
            + 1) := by
            cases d2 with | zero => exact (hpos_eq _).symm | succ _ => rfl
          rw [h1, h2, hc]
    | negSucc m2 =>
      exfalso
      have h1 : (0 : ℤ) ≤ (m1 : ℤ) * ((d2 : ℤ) + 1) := by positivity
      have h2 : Int.negSucc m2 * ((d1 : ℤ) + 1) < 0 := Int.mul_neg_of_neg_of_pos
        (Int.negSucc_lt_zero m2) (by omega)
      change (m1 : ℤ) * ((d2 : ℤ) + 1) = _ at hmulQ; linarith
  | negSucc m1 =>
    cases n2 with
    | ofNat m2 =>
      exfalso
      have h1 : (0 : ℤ) ≤ (m2 : ℤ) * ((d1 : ℤ) + 1) := by positivity
      have h2 : Int.negSucc m1 * ((d2 : ℤ) + 1) < 0 := Int.mul_neg_of_neg_of_pos
        (Int.negSucc_lt_zero m1) (by omega)
      change _ = (m2 : ℤ) * ((d1 : ℤ) + 1) at hmulQ; linarith
    | negSucc m2 =>
      have hm : (m1 + 1) * (d2 + 1) = (m2 + 1) * (d1 + 1) := by
        have h' : -((m1 + 1 : ℤ)) * ((d2 : ℤ) + 1) = -((m2 + 1 : ℤ)) * ((d1 : ℤ) + 1) := by
          simpa [Int.negSucc_eq] using hmulQ
        have h'' : ((m1 + 1 : ℤ)) * ((d2 : ℤ) + 1) = ((m2 + 1 : ℤ)) * ((d1 : ℤ) + 1) := by linarith
        exact_mod_cast h''
      have hsh_eq : (m1 + 1).shiftLeft 56 * (d2 + 1) = (m2 + 1).shiftLeft 56 * (d1 + 1) := by
        rw [hsh, hsh]; calc (m1 + 1) * 2 ^ 56 * (d2 + 1) = ((m1 + 1) * (d2 + 1)) * 2 ^ 56 := by ring
          _ = ((m2 + 1) * (d1 + 1)) * 2 ^ 56 := by rw [hm]
          _ = (m2 + 1) * 2 ^ 56 * (d1 + 1) := by ring
      have hc := fj_packQRNegK_congr (Nat.succ_pos d1) (Nat.succ_pos d2) hsh_eq
      have h1 : siPackQR56K ⟨Int.negSucc m1, d1⟩ = packQRNegK ((m1 + 1).shiftLeft 56) (d1 + 1) := by
        cases d1 with | zero => exact (hneg_eq _).symm | succ _ => rfl
      have h2 : siPackQR56K ⟨Int.negSucc m2, d2⟩ = packQRNegK ((m2 + 1).shiftLeft 56) (d2 + 1) := by
        cases d2 with | zero => exact (hneg_eq _).symm | succ _ => rfl
      rw [h1, h2, hc]

theorem fj_a_false_iff {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true) (i : Fin 6) :
    (mkSBox56 cur).a.get i = false ↔ V2Sound.qrToQ (cur.lo i) = V2Sound.qrToQ (cur.hi i) := by
  have hle : V2Sound.qrToQ (cur.lo i) ≤ V2Sound.qrToQ (cur.hi i) := by
    have h := V2Sound.qrToQ_le_R (List.all_eq_true.mp hv i (List.mem_finRange i))
    exact_mod_cast h
  have ha : (mkSBox56 cur).a.get i = decide (0 < (mkSBox56 cur).w.get i) := (V2Sound.mkSBox56_ok
    hv).a_eq i
  have hw : (mkSBox56 cur).w.get i = packQRUpNat56K (OxCompact.qrRad (cur.lo i) (cur.hi i)) := by
    unfold mkSBox56 mkSBox56K; fin_cases i <;> rfl
  rw [ha, decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero, hw, fj_packQRUpNat56_eq_zero_iff,
    V2Sound.qrRad_toQ_v2]
  constructor
  · intro h; linarith
  · intro h; linarith

theorem fj_boxSplitLeft_a_false (cur : CBox6) (dim : Fin 6) (cut : OxI.QR) (i : Fin 6)
    (hcur : (mkSBox56 cur).a.get i = false)
    (hc : (cur.lo dim).le cut = true ∧ cut.le (cur.hi dim) = true)
    (hv : boxValidB cur.lo cur.hi = true) :
    (mkSBox56 (boxSplitLeft cur dim cut)).a.get i = false := by
  have hvs : boxValidB (boxSplitLeft cur dim cut).lo (boxSplitLeft cur dim cut).hi = true := by
    simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies]
    intro j
    by_cases hj : j = dim
    · subst hj; simpa [boxSplitLeft] using hc.1
    · simpa [boxSplitLeft, hj] using List.all_eq_true.mp hv j (List.mem_finRange j)
  rw [fj_a_false_iff hvs i]
  have heq := (fj_a_false_iff hv i).mp hcur
  by_cases hi : i = dim
  · subst hi
    have h1 : V2Sound.qrToQ (cur.lo i) ≤ V2Sound.qrToQ cut := by
      exact_mod_cast V2Sound.qrToQ_le_R hc.1
    have h2 : V2Sound.qrToQ cut ≤ V2Sound.qrToQ (cur.hi i) := by
      exact_mod_cast V2Sound.qrToQ_le_R hc.2
    simp only [boxSplitLeft, ↓reduceIte]; linarith
  · simp only [boxSplitLeft, hi, ↓reduceIte]; exact heq

theorem fj_boxSplitRight_a_false (cur : CBox6) (dim : Fin 6) (cut : OxI.QR) (i : Fin 6)
    (hcur : (mkSBox56 cur).a.get i = false)
    (hc : (cur.lo dim).le cut = true ∧ cut.le (cur.hi dim) = true)
    (hv : boxValidB cur.lo cur.hi = true) :
    (mkSBox56 (boxSplitRight cur dim cut)).a.get i = false := by
  have hvs : boxValidB (boxSplitRight cur dim cut).lo (boxSplitRight cur dim cut).hi = true := by
    simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies]
    intro j
    by_cases hj : j = dim
    · subst hj; simpa [boxSplitRight] using hc.2
    · simpa [boxSplitRight, hj] using List.all_eq_true.mp hv j (List.mem_finRange j)
  rw [fj_a_false_iff hvs i]
  have heq := (fj_a_false_iff hv i).mp hcur
  by_cases hi : i = dim
  · subst hi
    have h1 : V2Sound.qrToQ (cur.lo i) ≤ V2Sound.qrToQ cut := by
      exact_mod_cast V2Sound.qrToQ_le_R hc.1
    have h2 : V2Sound.qrToQ cut ≤ V2Sound.qrToQ (cur.hi i) := by
      exact_mod_cast V2Sound.qrToQ_le_R hc.2
    simp only [boxSplitRight, ↓reduceIte]; linarith
  · simp only [boxSplitRight, hi, ↓reduceIte]; exact heq

theorem fj_boxPinFace_a_false (cur : CBox6) (dim : Fin 6) (toHi : Bool) (i : Fin 6)
    (hcur : (mkSBox56 cur).a.get i = false)
    (hv : boxValidB cur.lo cur.hi = true) :
    (mkSBox56 (boxPinFace cur dim toHi)).a.get i = false := by
  have hvs : boxValidB (boxPinFace cur dim toHi).lo (boxPinFace cur dim toHi).hi = true := by
    simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies]
    intro j
    by_cases hj : j = dim
    · subst hj; cases toHi <;> simp only [boxPinFace, ↓reduceIte] <;>
        exact (OxCompact.qrVal_le _ _).mpr le_rfl
    · simpa [boxPinFace, hj] using List.all_eq_true.mp hv j (List.mem_finRange j)
  rw [fj_a_false_iff hvs i]
  by_cases hi : i = dim
  · subst hi; cases toHi <;> simp [boxPinFace]
  · simp only [boxPinFace, hi, ↓reduceIte]; exact (fj_a_false_iff hv i).mp hcur

/-! ## Shared Analytic Helpers for `FastJet3/4/5Sound` -/

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (qrVal_le)
open Kepler.Nli.Engines.OxCompact.Partial2 (partial1 partial2 coord)

theorem fj_boxValidB_of_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    boxValidB b.lo b.hi = true := by
  simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies]
  intro i
  exact (qrVal_le (b.lo i) (b.hi i)).mpr (by exact_mod_cast le_trans (hx i).1 (hx i).2)

theorem fj_siMem_two : V2Sound.siMem phSiTwo 2 := by
  unfold V2Sound.siMem phSiTwo pSNat56; norm_num

theorem fj_siMem_four : V2Sound.siMem phSiFour 4 := by
  unfold V2Sound.siMem phSiFour pSNat56; norm_num

theorem fj_siMem_eight : V2Sound.siMem phSiEight 8 := by
  unfold V2Sound.siMem phSiEight pSNat56; norm_num

theorem fj_siMem_sixteen : V2Sound.siMem phSiSixteen 16 := by
  unfold V2Sound.siMem phSiSixteen pSNat56; norm_num

theorem fj_arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have hdiv : (t + 1) / (1 - t * 1) = (t + 1) * (1 - t)⁻¹ := by rw [mul_one, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem fj_arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have hdiv : (t + -1) / (1 - t * -1) = (t - 1) * (t + 1)⁻¹ := by
    have h1 : t + -1 = t - 1 := by ring
    have h2 : 1 - t * -1 = t + 1 := by ring
    rw [h1, h2, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem fj_sqrt_4_mul_sq {y D : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D := by
  have h1 : 4 * (y * y) * D = (2 * y) * (2 * y) * D := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]

theorem fj_partial1_coord (k i : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun y : Fin 6 → ℝ => y k) x = if i = k then 1 else 0 := by
  have hfd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt (x := x)
  unfold partial1
  have heq : (fun y : Fin 6 → ℝ => y k) = ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 =>
    ℝ) k) := rfl
  rw [heq, hfd.fderiv]; simp [coord, Pi.single_apply, eq_comm]

theorem fj_partial2_coord (k j i : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y : Fin 6 → ℝ => y k) x = 0 := by
  unfold partial2
  rw [show (fun y => partial1 i (fun z : Fin 6 → ℝ => z k) y) = fun _ => if i = k then 1 else 0 from
    funext (fj_partial1_coord k i)]
  simp

theorem fj_linCoord_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) (k : Fin 6) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x k)
      (.lin ((mkSBox56 b).c.get k)
        (match k.val with
         | 0 => ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩
         | 1 => ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩
         | 2 => ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩
         | 3 => ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩
         | 4 => ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩
         | _ => ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)) := by
  refine {
    diff2 := fun x _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ)
      k).contDiff.contDiffAt
    v_mem := hb.c_mem k
    g_mem := fun i _ => by
      rw [fj_partial1_coord k i]
      fin_cases k <;> fin_cases i <;>
        (simp only [SJet56.getG, SVec6.get];
         first | exact V2Sound.siMem_one | simp [V2Sound.siMem])
    e_mem := fun i j _ _ ξ _ => by rw [fj_partial2_coord k j i ξ]; simp [SJet56.getE, V2Sound.siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [fj_partial1_coord k i x, fj_partial1_coord k i
      (V2Sound.boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

theorem fj_linAff_encl {b : CBox6} (k : Fin 6) (slope offset base : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b k - base) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x k - base) * slope)
      (.lin vS
        (match k.val with
         | 0 => ⟨sS, .zero, .zero, .zero, .zero, .zero⟩
         | 1 => ⟨.zero, sS, .zero, .zero, .zero, .zero⟩
         | 2 => ⟨.zero, .zero, sS, .zero, .zero, .zero⟩
         | 3 => ⟨.zero, .zero, .zero, sS, .zero, .zero⟩
         | 4 => ⟨.zero, .zero, .zero, .zero, sS, .zero⟩
         | _ => ⟨.zero, .zero, .zero, .zero, .zero, sS⟩)) := by
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      partial1 i (fun y : Fin 6 → ℝ => offset + (y k - base) * slope) x = if i = k then slope else 0
        := by
    intro i x
    have hfd : HasFDerivAt (fun y : Fin 6 → ℝ => offset + (y k - base) * slope)
        (slope • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x := by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt (x
        := x)
      simpa [add_zero, sub_zero, mul_comm] using (hproj.sub_const base).mul_const slope |>.const_add
        offset
    unfold partial1; rw [hfd.fderiv]
    simp [coord, Pi.single_apply, eq_comm]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ),
      partial2 j i (fun y : Fin 6 → ℝ => offset + (y k - base) * slope) x = 0 := by
    intro j i x; unfold partial2
    rw [show (fun y => partial1 i (fun z : Fin 6 → ℝ => offset + (z k - base) * slope) y) =
      fun _ => if i = k then slope else 0 from funext (hp1 i)]
    simp
  refine {
    diff2 := fun x _ => by
      have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt
        (x := x) (n := (2 : ℕ∞))
      exact contDiffAt_const.add ((hc.sub contDiffAt_const).mul contDiffAt_const)
    v_mem := hv
    g_mem := fun i _ => by
      rw [hp1 i]
      fin_cases k <;> fin_cases i <;>
        (simp only [SJet56.getG, SVec6.get];
         first | exact hs | simp [V2Sound.siMem])
    e_mem := fun i j _ _ ξ _ => by rw [hp2 j i ξ]; simp [SJet56.getE, V2Sound.siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (V2Sound.boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

theorem fj_linAff0_encl {b : CBox6} (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 0 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 0 - 2) * slope)
      (.lin vS ⟨sS, .zero, .zero, .zero, .zero, .zero⟩) :=
  fj_linAff_encl 0 slope offset 2 hs hv

theorem fj_linAff1_encl {b : CBox6} (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 1 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 1 - 2) * slope)
      (.lin vS ⟨.zero, sS, .zero, .zero, .zero, .zero⟩) :=
  fj_linAff_encl 1 slope offset 2 hs hv

theorem fj_linAff2_encl {b : CBox6} (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 2 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 2 - 2) * slope)
      (.lin vS ⟨.zero, .zero, sS, .zero, .zero, .zero⟩) :=
  fj_linAff_encl 2 slope offset 2 hs hv

theorem fj_twoEulerAY_pos_of_ear_d_le_4 {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 0 ≤ d ∧ d ≤ 4) :
    0 < twoEulerAY y0 y1 y2 d 2 2 := by
  rw [show twoEulerAY y0 y1 y2 d 2 2 = y0 * ((y1 + y2) ^ 2 - d ^ 2) + y1 * (y0 ^ 2 + y2 ^ 2 - 4) +
    y2 * (y0 ^ 2 + y1 ^ 2 - 4) by unfold twoEulerAY; ring]
  have h1' : 0 ≤ (y1 + y2) ^ 2 - d ^ 2 := by nlinarith
  nlinarith

theorem fj_a_false_of_sub {root cur : CBox6} (i : Fin 6)
    (hv : boxValidB cur.lo cur.hi = true)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (ha : (mkSBox56 root).a.get i = false) :
    (mkSBox56 cur).a.get i = false := by
  have hvcur : ∀ j : Fin 6, (V2Sound.qrToQ (cur.lo j) : ℝ) ≤ (V2Sound.qrToQ (cur.hi j) : ℝ) := fun j
    =>
    V2Sound.qrToQ_le_R (List.all_eq_true.mp hv j (List.mem_finRange j))
  have hloM : (tBox cur).mem (fun j => (V2Sound.qrToQ (cur.lo j) : ℝ)) := fun j => ⟨le_rfl, hvcur j⟩
  have hhiM : (tBox cur).mem (fun j => (V2Sound.qrToQ (cur.hi j) : ℝ)) := fun j => ⟨hvcur j, le_rfl⟩
  have hvr : boxValidB root.lo root.hi = true := fj_boxValidB_of_mem (hsub _ hloM)
  have hroot_eq : (V2Sound.qrToQ (root.lo i) : ℝ) = (V2Sound.qrToQ (root.hi i) : ℝ) := by
    exact_mod_cast (fj_a_false_iff hvr i).mp ha
  have hrlo : (V2Sound.qrToQ (root.lo i) : ℝ) ≤ (V2Sound.qrToQ (cur.lo i) : ℝ) ∧
      (V2Sound.qrToQ (cur.lo i) : ℝ) ≤ (V2Sound.qrToQ (root.hi i) : ℝ) := hsub _ hloM i
  have hrhi : (V2Sound.qrToQ (root.lo i) : ℝ) ≤ (V2Sound.qrToQ (cur.hi i) : ℝ) ∧
      (V2Sound.qrToQ (cur.hi i) : ℝ) ≤ (V2Sound.qrToQ (root.hi i) : ℝ) := hsub _ hhiM i
  refine (fj_a_false_iff hv i).mpr ?_
  have : (V2Sound.qrToQ (cur.lo i) : ℝ) = (V2Sound.qrToQ (cur.hi i) : ℝ) := by
    linarith [hrlo.1, hrlo.2, hrhi.1, hrhi.2, hvcur i, hroot_eq]
  exact_mod_cast this

theorem fj_dih_sol_eq {x : Fin 6 → ℝ}
    (hpos : ∀ i : Fin 6, 0 < x i) (hDel : 0 < AnalyticTetra56Sound.tDeltaY x) :
    let d0 := Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4At0Y x) * (x 0 * (Real.sqrt
      (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)
    let d1 := Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4At1Y x) * (x 1 * (Real.sqrt
      (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)
    let d2 := Real.pi / 2 + Real.arctan (-(AnalyticTetra56Sound.tD4At2Y x) * (x 2 * (Real.sqrt
      (AnalyticTetra56Sound.tDeltaY x) * 2))⁻¹)
    d0 = dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    d1 = dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) ∧
    d2 = dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
  have hDy : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hDel
  refine ⟨?_, ?_, ?_⟩
  · rw [Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos 0) hDy]
    have hsq : x 0 * (Real.sqrt (deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) * 2) =
        Real.sqrt (4 * (x 0 * x 0) * deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
      rw [fj_sqrt_4_mul_sq (hpos 0)]; ring
    simp only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX,
      AnalyticTetra56Sound.tD4At0Y,
      AnalyticTetra56Sound.tDeltaX4, deltaY, deltaX, deltaX4] at hsq ⊢
    rw [hsq]
  · have hsym : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
        deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaY deltaX; ring
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos 1) (by rw [hsym]; exact hDy), hsym]
    have hsq : x 1 * (Real.sqrt (deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) * 2) =
        Real.sqrt (4 * (x 1 * x 1) * deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
      rw [fj_sqrt_4_mul_sq (hpos 1)]; ring
    simp only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX,
      AnalyticTetra56Sound.tD4At1Y,
      AnalyticTetra56Sound.tDeltaX4, deltaY, deltaX, deltaX4] at hsq ⊢
    rw [hsq]
  · have hsym : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
        deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold deltaY deltaX; ring
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos 2) (by rw [hsym]; exact hDy), hsym]
    have hsq : x 2 * (Real.sqrt (deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) * 2) =
        Real.sqrt (4 * (x 2 * x 2) * deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
      rw [fj_sqrt_4_mul_sq (hpos 2)]; ring
    simp only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX,
      AnalyticTetra56Sound.tD4At2Y,
      AnalyticTetra56Sound.tDeltaX4, deltaY, deltaX, deltaX4] at hsq ⊢
    rw [hsq]

theorem fj_sol_eq_of_geom {x : Fin 6 → ℝ}
    (hpos : ∀ i : Fin 6, 0 < x i)
    (hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hDel : 0 < AnalyticTetra56Sound.tDeltaY x) :
    Real.arctan (Real.sqrt (AnalyticTetra56Sound.tDeltaY x) * (AnalyticTetra56Sound.tEulerA2Y x)⁻¹)
      * 2 =
      solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h := solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos 0) (hpos 1) (hpos 2)
    hu1 hu2 hu3 hea hDel
  rw [h]; congr 2
  simp only [AnalyticTetra56Sound.tDeltaY, AnalyticTetra56Sound.tDeltaX,
    AnalyticTetra56Sound.tEulerA2Y,
    AnalyticTetra56Sound.tTwoEulerAY, deltaY, deltaX, twoEulerAY]
  congr 1; ring

theorem fj_checkPhTree_sound_of_eq
    {α : Type}
    {chk : List α → List (Fin 6 × Fin 6) → CBox6 → LpTreeL2Plus → Bool}
    {toDirect : α → SBox56 → Nat → List OxI.QR → Option SJet56}
    {evs : List α} {Fs : List ((Fin 6 → ℝ) → ℝ)} {root : CBox6}
    (hlen : evs.length = Fs.length)
    (hspec : ∀ (idx : Nat) (e : α), evs[idx]? = some e →
      ∃ F, Fs[idx]? = some F ∧ PhDirectSpec root (toDirect e) F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : chk evs symPairs root tree = true)
    (heq : chk evs symPairs root tree = checkPhTreeDirect (evs.map toDirect) symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → ∃ F ∈ Fs, 0 < F x := by
  intro x hx hsym
  rw [heq] at hchk
  exact checkPhTreeDirect_sound (evs.map toDirect) Fs root (by simp [hlen])
    (fun idx e he => by
      rw [List.getElem?_map] at he
      cases hget : evs[idx]? with
      | none => simp [hget] at he
      | some a =>
        rw [hget, Option.map_some, Option.some.injEq] at he
        subst he
        exact hspec idx a hget)
    tree symPairs root (fun _ h => h) hchk x hx hsym

end Kepler.Text.Local.PentHexDirect
