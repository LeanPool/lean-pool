/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2
public import LeanPool.Kepler.Nli.Engines.OxCompact.Partial2
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Flat Core V2Arith Sound

Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound — Zero-`Taylor*` Mathlib Soundness for `FlatCoreV2`.

Proves full real-number soundness (True Standard Three: `[propext, Classical.choice, Quot.sound]`)
for the `SI` + `Tree4` + compact `SJet56` engine in `FlatCoreV2.lean` using ONLY pure Mathlib +
`OxCompact.Partial2` (ZERO direct or transitive imports of `TaylorSecond*` / `TaylorCert*` /
`CoreSound*`!):
1. `siMem` soundness for all `SI` ops (`neg`, `dbl`, `abs`, `wAbs`, `inflate`, `add`, `sub`,
   `mul56`, `packQR56`, `inv56`, `invPos56`, `sqrtBr56`, half-range `atanValue56`, `atanFirst56`,
   `capTight56`).
2. `Tree4.get_setAux` structural O(1) lookup invariant (`i < 4^fuel`).
3. `SBoxOk` & `SActiveEncl` invariants + step soundness for all `SJet56` ops (`add`, `sub`,
   `mulK`, `sqr`, `mulS`, `unary`, `inv`, `sqrt`, `atan`).
4. Generic `sEvalRoot56_sound` (parameterized over any tag-7 table & `invPosOnly : Bool`),
   `sEvalRoot56_ne_nil`, `sEvalRoot56_prefix_sqrt_pos`, and `sSlackOk56_pos`.

Shared by `LpCompact.FlatCoreSound`, `RestCompact.Flat56Sound`, `FlatJet56.Sound`, and
`T11Direct.K2Flat56Sound`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact.V2Sound

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology BigOperators


/-! ## 1. Elementary `Nat` / `Int` / `ℝ` Fixed-Point Lemmas (`2^56`) -/

/-- Interpret the encoded numerator and positive denominator as a rational number. -/
def qrToQ (q : QR) : ℚ := (q.n : ℚ) / ((q.d : ℚ) + 1)

/-- Every coordinate lies between its rational box endpoints interpreted as reals. -/
def boxMemV2 (b : CBox6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ)

/-- Coordinatewise real midpoint of the rational certificate box. -/
noncomputable def boxMidV2 (b : CBox6) : Fin 6 → ℝ :=
  fun i => (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ)

theorem pSNat56_pos_R : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
theorem pSNat56_eq_pow : pSNat56 = 2 ^ 56 := by decide
theorem pSSqNat56_R : (pSSqNat56 : ℝ) = (pSNat56 : ℝ) * (pSNat56 : ℝ) := by
  norm_num [pSSqNat56, pSNat56]
theorem pSCubeNat56_R : (pSCubeNat56 : ℝ) = (pSNat56 : ℝ) * (pSNat56 : ℝ) * (pSNat56 : ℝ) := by
  norm_num [pSCubeNat56, pSNat56]

theorem nat_shiftRight_eq_div_pow (n k : Nat) : Nat.shiftRight n k = n / 2 ^ k :=
  Nat.shiftRight_eq_div_pow n k

theorem nat_shiftLeft_eq_mul_pow (n k : Nat) : Nat.shiftLeft n k = n * 2 ^ k :=
  Nat.shiftLeft_eq n k

theorem nat_shiftRight_le_div (n k : Nat) :
    ((Nat.shiftRight n k : Nat) : ℝ) ≤ (n : ℝ) / ((2 ^ k : Nat) : ℝ) := by
  rw [nat_shiftRight_eq_div_pow]
  have hpos : (0 : ℝ) < ((2 ^ k : Nat) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have hnat : n / 2 ^ k * 2 ^ k ≤ n := Nat.div_mul_le_self n (2 ^ k)
  exact_mod_cast hnat

theorem nat_div_le_shiftRight_add_one (n k : Nat) :
    (n : ℝ) / ((2 ^ k : Nat) : ℝ) ≤ ((Nat.shiftRight n k + 1 : Nat) : ℝ) := by
  rw [nat_shiftRight_eq_div_pow]
  have hpos : (0 : ℝ) < ((2 ^ k : Nat) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hnat : n < (n / 2 ^ k + 1) * 2 ^ k := by
    have h1 := Nat.div_add_mod n (2 ^ k)
    have h2 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n / 2 ^ k)]; omega
  have : (n : ℝ) < ((n / 2 ^ k + 1 : Nat) : ℝ) * ((2 ^ k : Nat) : ℝ) := by exact_mod_cast hnat
  linarith

theorem nat_shiftRight56_le (n : Nat) :
    ((Nat.shiftRight n 56 : Nat) : ℝ) ≤ (n : ℝ) / (pSNat56 : ℝ) := by
  rw [pSNat56_eq_pow]; exact nat_shiftRight_le_div n 56

theorem nat_div_le_shiftRight56_add_one (n : Nat) :
    (n : ℝ) / (pSNat56 : ℝ) ≤ ((Nat.shiftRight n 56 + 1 : Nat) : ℝ) := by
  rw [pSNat56_eq_pow]; exact nat_div_le_shiftRight_add_one n 56

theorem nat_div_le_ceilShift56 (n : Nat) :
    (n : ℝ) / (pSNat56 : ℝ) ≤ (natCeilShift56 n : ℝ) := by
  cases n with
  | zero => simp [natCeilShift56]
  | succ m =>
      unfold natCeilShift56; dsimp only
      rw [nat_shiftRight_eq_div_pow, pSNat56_eq_pow]
      have hpos : (0 : ℝ) < ((2 ^ 56 : Nat) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have hnat : m + 1 ≤ (m / 2 ^ 56 + 1) * 2 ^ 56 := by
        have h1 := Nat.div_add_mod m (2 ^ 56)
        have h2 : m % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt m (by decide)
        rw [Nat.add_mul, one_mul, Nat.mul_comm (m / 2 ^ 56)]; omega
      exact_mod_cast hnat

theorem nat_div_le_ceilShift57 (n : Nat) :
    (n : ℝ) / (2 * (pSNat56 : ℝ)) ≤ (natCeilShift57 n : ℝ) := by
  have h57 : (2 : ℝ) * (pSNat56 : ℝ) = ((2 ^ 57 : Nat) : ℝ) := by norm_num [pSNat56]
  rw [h57]
  cases n with
  | zero => simp [natCeilShift57]
  | succ m =>
      unfold natCeilShift57; dsimp only
      rw [nat_shiftRight_eq_div_pow]
      have hpos : (0 : ℝ) < ((2 ^ 57 : Nat) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have hnat : m + 1 ≤ (m / 2 ^ 57 + 1) * 2 ^ 57 := by
        have h1 := Nat.div_add_mod m (2 ^ 57)
        have h2 : m % 2 ^ 57 < 2 ^ 57 := Nat.mod_lt m (by decide)
        rw [Nat.add_mul, one_mul, Nat.mul_comm (m / 2 ^ 57)]; omega
      exact_mod_cast hnat

theorem nat_div_le_R (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

theorem nat_div_le_ceilDiv (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (natCeilDiv a b : ℝ) := by
  unfold natCeilDiv
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm] at h1
    have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
    omega
  exact_mod_cast hnat

theorem nat_shiftLeft56_R (n : Nat) :
    ((Nat.shiftLeft n 56 : Nat) : ℝ) = (n : ℝ) * (pSNat56 : ℝ) := by
  rw [nat_shiftLeft_eq_mul_pow, pSNat56_eq_pow]; push_cast; rfl

theorem qrToQ_le_R {a b : QR} (h : a.le b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold QR.le at h; simp only [decide_eq_true_eq] at h
  unfold qrToQ; push_cast
  have hda : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hdb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hda hdb]
  exact_mod_cast h

theorem qrMid_toQ_v2 (a b : QR) :
    qrToQ (qrMid a b) = (qrToQ a + qrToQ b) / 2 := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  unfold qrMid qrToQ; dsimp only
  by_cases hd : (ad == bd) = true
  · simp only [hd, ↓reduceIte]
    have hdeq : ad = bd := by simpa using hd
    subst hdeq
    have hne : (ad : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    unfold QR.add QR.mul OxI.dHalf; dsimp only
    have hda : (ad : ℚ) + 1 ≠ 0 := by positivity
    have hdb : (bd : ℚ) + 1 ≠ 0 := by positivity
    have hp1 : 1 ≤ (ad + 1) * (bd + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp2 : 1 ≤ ((ad + 1) * (bd + 1) - 1 + 1) * (1 + 1) := Nat.mul_pos (by omega) (by decide)
    have hden : ((((ad + 1) * (bd + 1) - 1 + 1) * (1 + 1) - 1 : Nat) : ℚ) + 1 =
        2 * (((ad : ℚ) + 1) * ((bd : ℚ) + 1)) := by
      have hnat : ((ad + 1) * (bd + 1) - 1 + 1) * (1 + 1) - 1 + 1 = 2 * ((ad + 1) * (bd + 1)) := by
        rw [Nat.sub_add_cancel hp2, Nat.sub_add_cancel hp1]; ring
      exact_mod_cast hnat
    rw [hden]; push_cast; field_simp [hda, hdb]

theorem qrRad_toQ_v2 (a b : QR) :
    qrToQ (qrRad a b) = (qrToQ b - qrToQ a) / 2 := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  unfold qrRad qrToQ; dsimp only
  by_cases hd : (ad == bd) = true
  · simp only [hd, ↓reduceIte]
    have hdeq : ad = bd := by simpa using hd
    subst hdeq
    have hne : (ad : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    unfold QR.sub QR.mul OxI.dHalf; dsimp only
    have hda : (ad : ℚ) + 1 ≠ 0 := by positivity
    have hdb : (bd : ℚ) + 1 ≠ 0 := by positivity
    have hp1 : 1 ≤ (bd + 1) * (ad + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp2 : 1 ≤ ((bd + 1) * (ad + 1) - 1 + 1) * (1 + 1) := Nat.mul_pos (by omega) (by decide)
    have hden : ((((bd + 1) * (ad + 1) - 1 + 1) * (1 + 1) - 1 : Nat) : ℚ) + 1 =
        2 * (((bd : ℚ) + 1) * ((ad : ℚ) + 1)) := by
      have hnat : ((bd + 1) * (ad + 1) - 1 + 1) * (1 + 1) - 1 + 1 = 2 * ((bd + 1) * (ad + 1)) := by
        rw [Nat.sub_add_cancel hp2, Nat.sub_add_cancel hp1]; ring
      exact_mod_cast hnat
    rw [hden]; push_cast; field_simp [hda, hdb]

/-! ## 2. Real Membership `siMem` & All `SI` Arithmetic Soundness Lemmas -/

/-- Membership of a real value in the signed fixed-point interval. -/
def siMem (I : SI) (v : ℝ) : Prop :=
  match I with
  | .zero    => v = 0
  | .pos a b => (a : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ (b : ℝ) / (pSNat56 : ℝ)
  | .neg a b => -(a : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ -(b : ℝ) / (pSNat56 : ℝ)
  | .mix a b => -(a : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ (b : ℝ) / (pSNat56 : ℝ)

theorem siMem_iff_fqi {I : SI} {v : ℝ} :
    siMem I v ↔ ((siToFQI I).lo : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ ((siToFQI I).hi : ℝ) / (pSNat56 : ℝ)
      := by
  have hneg : ∀ n : Nat, ((Int.negOfNat n : Int) : ℝ) = -(n : ℝ) := by
    intro n; cases n with | zero => simp [Int.negOfNat] | succ k => simp [Int.negOfNat]
  cases I with
  | zero =>
      simp only [siMem, siToFQI, fqiZero, Int.cast_zero, zero_div]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
  | pos a b => simp [siMem, siToFQI]
  | neg a b => simp [siMem, siToFQI, hneg, neg_div]
  | mix a b => simp [siMem, siToFQI, hneg, neg_div]

theorem fqi_to_siMem {I : FQI} {v : ℝ}
    (hlo : (I.lo : ℝ) / (pSNat56 : ℝ) ≤ v) (hhi : v ≤ (I.hi : ℝ) / (pSNat56 : ℝ)) :
    siMem (fqiToSI I) v := by
  have hpS := pSNat56_pos_R
  have hle : I.lo ≤ I.hi := by
    have : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right hpS).mp (le_trans hlo hhi)
    exact_mod_cast this
  rcases I with ⟨il, ih⟩
  unfold fqiToSI; dsimp only at hlo hhi hle ⊢
  cases il with
  | ofNat a =>
      cases ih with
      | ofNat b =>
          cases b with
          | zero =>
              have ha0 : a = 0 := by
                have : (a : Int) ≤ (0 : Int) := hle; omega
              subst ha0
              change v = 0
              simpa only [Int.ofNat_eq_natCast, Int.ofNat_zero, Int.cast_zero, zero_div]
                using le_antisymm hhi hlo
          | succ b' => exact ⟨hlo, hhi⟩
      | negSucc b =>
          exfalso; have : (0 : Int) ≤ Int.ofNat a := Int.natCast_nonneg a
          have : Int.negSucc b < 0 := Int.negSucc_lt_zero b
          omega
  | negSucc a =>
      cases ih with
      | negSucc b =>
          simp only [Int.cast_negSucc] at hlo hhi
          dsimp only [siMem]; push_cast at hlo hhi ⊢
          rw [neg_div] at hlo hhi
          rw [neg_div, neg_div]
          exact ⟨by linarith, by linarith⟩
      | ofNat b =>
          cases b with
          | zero =>
              change siMem (.neg (a + 1) 0) v
              simp only [Int.cast_negSucc] at hlo
              dsimp only [siMem]; push_cast at hlo ⊢
              rw [neg_div] at hlo ⊢
              have hhi' : v ≤ 0 := by simpa using hhi
              exact ⟨by linarith, by simpa using hhi'⟩
          | succ b' =>
              change siMem (.mix (a + 1) (b' + 1)) v
              simp only [Int.cast_negSucc] at hlo
              dsimp only [siMem]; push_cast at hlo ⊢
              rw [neg_div] at hlo ⊢
              have hhi' : v ≤ ((b' + 1 : Nat) : ℝ) / (pSNat56 : ℝ) := by simpa using hhi
              exact ⟨by linarith, by push_cast at hhi' ⊢; exact hhi'⟩

theorem siMem_zero : siMem .zero 0 := rfl

theorem siMem_one : siMem siOne56 1 := by
  unfold siMem siOne56; dsimp only
  rw [div_self (ne_of_gt pSNat56_pos_R)]
  exact ⟨le_rfl, le_rfl⟩

theorem siMem_neg {I : SI} {v : ℝ} (h : siMem I v) : siMem (siNeg I) (-v) := by
  cases I with
  | zero =>
      change v = 0 at h
      subst v
      change -(0 : ℝ) = 0
      exact neg_zero
  | pos a b => simp only [siMem, siNeg, neg_div] at h ⊢; exact ⟨by linarith, by linarith⟩
  | neg a b => simp only [siMem, siNeg, neg_div] at h ⊢; exact ⟨by linarith, by linarith⟩
  | mix a b => simp only [siMem, siNeg, neg_div] at h ⊢; exact ⟨by linarith, by linarith⟩

theorem siMem_dbl {I : SI} {v : ℝ} (h : siMem I v) : siMem (siDbl I) (v + v) := by
  cases I with
  | zero =>
      change v = 0 at h
      subst v
      change (0 : ℝ) + 0 = 0
      exact add_zero 0
  | pos a b =>
      simp only [siMem, siDbl, Nat.cast_add, add_div] at h ⊢; exact ⟨by linarith, by linarith⟩
  | neg a b =>
      simp only [siMem, siDbl, Nat.cast_add, neg_add, add_div, neg_div] at h ⊢
      exact ⟨by linarith, by linarith⟩
  | mix a b =>
      simp only [siMem, siDbl, Nat.cast_add, neg_add, add_div, neg_div] at h ⊢
      exact ⟨by linarith, by linarith⟩

theorem siMem_abs {I : SI} {v : ℝ} (h : siMem I v) :
    |v| ≤ (siAbs I : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  cases I with
  | zero => simp [siMem, siAbs] at h ⊢; simp [h]
  | pos a b =>
      dsimp only [siMem] at h; dsimp only [siAbs]
      have ha : (0 : ℝ) ≤ (a : ℝ) / (pSNat56 : ℝ) := by positivity
      have hb : (0 : ℝ) ≤ (b : ℝ) / (pSNat56 : ℝ) := by positivity
      rw [abs_le]; exact ⟨by linarith [h.1], h.2⟩
  | neg a b =>
      dsimp only [siMem] at h; dsimp only [siAbs]
      have ha : (0 : ℝ) ≤ (a : ℝ) / (pSNat56 : ℝ) := by positivity
      have hb : (0 : ℝ) ≤ (b : ℝ) / (pSNat56 : ℝ) := by positivity
      rw [neg_div, neg_div] at h
      rw [abs_le]; exact ⟨h.1, by linarith [h.2]⟩
  | mix a b =>
      dsimp only [siMem] at h; dsimp only [siAbs]
      rw [neg_div] at h
      rw [abs_le]
      split
      · rename_i hle
        have hleR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
        have hR : (a : ℝ) / (pSNat56 : ℝ) ≤ (b : ℝ) / (pSNat56 : ℝ) :=
          div_le_div_of_nonneg_right hleR (le_of_lt hpS)
        exact ⟨by linarith [h.1], h.2⟩
      · rename_i hgt
        have hleR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_of_not_ge hgt
        have hR : (b : ℝ) / (pSNat56 : ℝ) ≤ (a : ℝ) / (pSNat56 : ℝ) :=
          div_le_div_of_nonneg_right hleR (le_of_lt hpS)
        exact ⟨h.1, by linarith [h.2]⟩

theorem siMem_wAbs (w : Nat) {I : SI} {v : ℝ} (h : siMem I v) :
    (w : ℝ) * |v| ≤ (wAbs w I : ℝ) / (pSNat56 : ℝ) := by
  have heq : wAbs w I = w * siAbs I := by cases I <;> simp [wAbs, siAbs]
  rw [heq, Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (siMem_abs h) (Nat.cast_nonneg w)

private theorem siInflate_succ_zero (r' : Nat) :
    siInflate .zero (r' + 1) = .mix (r' + 1) (r' + 1) := rfl
private theorem siInflate_succ_pos (a b r' : Nat) :
    siInflate (.pos a b) (r' + 1) = if r' + 1 ≤ a then .pos (a - (r' + 1)) (b + (r' + 1)) else .mix
      (r' + 1 - a) (b + (r' + 1)) := rfl
private theorem siInflate_succ_neg (a b r' : Nat) :
    siInflate (.neg a b) (r' + 1) = if r' + 1 ≤ b then .neg (a + (r' + 1)) (b - (r' + 1)) else .mix
      (a + (r' + 1)) (r' + 1 - b) := rfl
private theorem siInflate_succ_mix (a b r' : Nat) :
    siInflate (.mix a b) (r' + 1) = .mix (a + (r' + 1)) (b + (r' + 1)) := rfl

theorem siMem_inflate {I : SI} {c v : ℝ} {r : Nat}
    (hc : siMem I c) (hd : |v - c| ≤ (r : ℝ) / (pSNat56 : ℝ)) :
    siMem (siInflate I r) v := by
  have hpS := pSNat56_pos_R
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  cases r with
  | zero =>
      simp only [Nat.cast_zero, zero_div] at hd1 hd2
      have hvc : v = c := by linarith
      rw [hvc]; exact hc
  | succ r' =>
      push_cast at hd1 hd2
      cases I with
      | zero =>
          rw [siInflate_succ_zero]; dsimp only [siMem] at hc ⊢
          rw [hc] at hd1 hd2; push_cast; rw [neg_div]; exact ⟨by linarith, by linarith⟩
      | pos a b =>
          rw [siInflate_succ_pos]; dsimp only [siMem] at hc
          split
          · rename_i hle
            dsimp only [siMem]; rw [Nat.cast_sub hle]; push_cast; simp only [sub_div, add_div]
            rw [add_div] at hd1 hd2; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
          · rename_i hgt
            have hle : a ≤ r' + 1 := Nat.le_of_not_ge hgt
            dsimp only [siMem]; rw [Nat.cast_sub hle]; push_cast; simp only [neg_div, sub_div,
              add_div]
            rw [add_div] at hd1 hd2; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      | neg a b =>
          rw [siInflate_succ_neg]; dsimp only [siMem] at hc; rw [neg_div, neg_div] at hc
          split
          · rename_i hle
            dsimp only [siMem]; rw [Nat.cast_sub hle]; push_cast; simp only [neg_div, sub_div,
              add_div]
            rw [add_div] at hd1 hd2; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
          · rename_i hgt
            have hle : b ≤ r' + 1 := Nat.le_of_not_ge hgt
            dsimp only [siMem]; rw [Nat.cast_sub hle]; push_cast; simp only [neg_div, sub_div,
              add_div]
            rw [add_div] at hd1 hd2; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      | mix a b =>
          rw [siInflate_succ_mix]; dsimp only [siMem] at hc ⊢; rw [neg_div] at hc ⊢
          push_cast; simp only [add_div]
          rw [add_div] at hd1 hd2; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

private theorem siMem_addP {a b : Nat} {J : SI} {x y : ℝ}
    (hx : siMem (.pos a b) x) (hy : siMem J y) : siMem (siAddP a b J) (x + y) := by
  have hpS := pSNat56_pos_R
  cases J with
  | zero =>
      change y = 0 at hy
      rw [hy, add_zero]
      exact hx
  | pos c d =>
      simp only [siAddP, siMem, Nat.cast_add, add_div] at hx hy ⊢
      exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  | neg c d =>
      dsimp only [siAddP]; dsimp only [siMem] at hx hy; rw [neg_div, neg_div] at hy
      have hab : a ≤ b := by
        have : (a : ℝ) ≤ (b : ℝ) := (div_le_div_iff_of_pos_right hpS).mp (le_trans hx.1 hx.2)
        exact_mod_cast this
      have hdc : d ≤ c := by
        have h1 : -((c : ℝ) / (pSNat56 : ℝ)) ≤ -((d : ℝ) / (pSNat56 : ℝ)) := le_trans hy.1 hy.2
        have h2 : (d : ℝ) / (pSNat56 : ℝ) ≤ (c : ℝ) / (pSNat56 : ℝ) := by linarith
        exact_mod_cast (div_le_div_iff_of_pos_right hpS).mp h2
      split
      · rename_i hca
        have hdb : d ≤ b := le_trans hdc (le_trans hca hab)
        dsimp only [siMem]; rw [Nat.cast_sub hca, Nat.cast_sub hdb, sub_div, sub_div]
        exact ⟨by linarith, by linarith⟩
      · rename_i hgt
        have hac : a ≤ c := Nat.le_of_not_ge hgt
        split
        · rename_i hbd
          dsimp only [siMem]; rw [Nat.cast_sub hac, Nat.cast_sub hbd, neg_div, neg_div, sub_div,
            sub_div]
          exact ⟨by linarith, by linarith⟩
        · rename_i hgt2
          have hdb : d ≤ b := Nat.le_of_not_ge hgt2
          dsimp only [siMem]; rw [Nat.cast_sub hac, Nat.cast_sub hdb, neg_div, sub_div, sub_div]
          exact ⟨by linarith, by linarith⟩
  | mix c d =>
      dsimp only [siAddP]; dsimp only [siMem] at hx hy; rw [neg_div] at hy
      split
      · rename_i hca
        dsimp only [siMem]; rw [Nat.cast_sub hca, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
      · rename_i hgt
        have hac : a ≤ c := Nat.le_of_not_ge hgt
        dsimp only [siMem]; rw [Nat.cast_sub hac, Nat.cast_add, neg_div, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩

private theorem siMem_addN {a b : Nat} {J : SI} {x y : ℝ}
    (hx : siMem (.neg a b) x) (hy : siMem J y) : siMem (siAddN a b J) (x + y) := by
  have hpS := pSNat56_pos_R
  cases J with
  | zero =>
      change y = 0 at hy
      rw [hy, add_zero]
      exact hx
  | pos c d =>
      dsimp only [siAddN]; dsimp only [siMem] at hx hy; rw [neg_div, neg_div] at hx
      have hba : b ≤ a := by
        have h1 : -((a : ℝ) / (pSNat56 : ℝ)) ≤ -((b : ℝ) / (pSNat56 : ℝ)) := le_trans hx.1 hx.2
        have h2 : (b : ℝ) / (pSNat56 : ℝ) ≤ (a : ℝ) / (pSNat56 : ℝ) := by linarith
        exact_mod_cast (div_le_div_iff_of_pos_right hpS).mp h2
      have hcd : c ≤ d := by
        have : (c : ℝ) ≤ (d : ℝ) := (div_le_div_iff_of_pos_right hpS).mp (le_trans hy.1 hy.2)
        exact_mod_cast this
      split
      · rename_i hac
        have hbd : b ≤ d := le_trans hba (le_trans hac hcd)
        dsimp only [siMem]; rw [Nat.cast_sub hac, Nat.cast_sub hbd, sub_div, sub_div]
        exact ⟨by linarith, by linarith⟩
      · rename_i hgt
        have hca : c ≤ a := Nat.le_of_not_ge hgt
        split
        · rename_i hdb
          dsimp only [siMem]; rw [Nat.cast_sub hca, Nat.cast_sub hdb, neg_div, neg_div, sub_div,
            sub_div]
          exact ⟨by linarith, by linarith⟩
        · rename_i hgt2
          have hbd : b ≤ d := Nat.le_of_not_ge hgt2
          dsimp only [siMem]; rw [Nat.cast_sub hca, Nat.cast_sub hbd, neg_div, sub_div, sub_div]
          exact ⟨by linarith, by linarith⟩
  | neg c d =>
      dsimp only [siAddN, siMem] at hx hy ⊢
      rw [neg_div, neg_div] at hx hy ⊢
      rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
      exact ⟨by linarith, by linarith⟩
  | mix c d =>
      dsimp only [siAddN]
      dsimp only [siMem] at hx hy
      rw [neg_div, neg_div] at hx
      rw [neg_div] at hy
      split
      · rename_i hdb
        dsimp only [siMem]; rw [Nat.cast_add, Nat.cast_sub hdb, neg_div, neg_div, add_div, sub_div]
        exact ⟨by linarith, by linarith⟩
      · rename_i hgt
        have hbd : b ≤ d := Nat.le_of_not_ge hgt
        dsimp only [siMem]; rw [Nat.cast_add, Nat.cast_sub hbd, neg_div, add_div, sub_div]
        exact ⟨by linarith, by linarith⟩

private theorem siMem_addM {a b : Nat} {J : SI} {x y : ℝ}
    (hx : siMem (.mix a b) x) (hy : siMem J y) : siMem (siAddM a b J) (x + y) := by
  cases J with
  | zero =>
      change y = 0 at hy
      rw [hy, add_zero]
      exact hx
  | pos c d =>
      dsimp only [siAddM]; dsimp only [siMem] at hx hy; rw [neg_div] at hx
      split
      · rename_i hac
        dsimp only [siMem]; rw [Nat.cast_sub hac, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
      · rename_i hgt
        have hca : c ≤ a := Nat.le_of_not_ge hgt
        dsimp only [siMem]; rw [Nat.cast_sub hca, Nat.cast_add, neg_div, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
  | neg c d =>
      dsimp only [siAddM]
      dsimp only [siMem] at hx hy
      rw [neg_div] at hx
      rw [neg_div, neg_div] at hy
      split
      · rename_i hbd
        dsimp only [siMem]; rw [Nat.cast_add, Nat.cast_sub hbd, neg_div, neg_div, add_div, sub_div]
        exact ⟨by linarith, by linarith⟩
      · rename_i hgt
        have hdb : d ≤ b := Nat.le_of_not_ge hgt
        dsimp only [siMem]; rw [Nat.cast_add, Nat.cast_sub hdb, neg_div, add_div, sub_div]
        exact ⟨by linarith, by linarith⟩
  | mix c d =>
      dsimp only [siAddM, siMem] at hx hy ⊢
      rw [neg_div] at hx hy ⊢
      rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
      exact ⟨by linarith, by linarith⟩

theorem siMem_add {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siAdd I J) (x + y) := by
  cases I with
  | zero =>
      change x = 0 at hx
      rw [hx, zero_add]
      exact hy
  | pos a b => exact siMem_addP hx hy
  | neg a b => exact siMem_addN hx hy
  | mix a b => exact siMem_addM hx hy

theorem siMem_sub {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siSub I J) (x - y) := by
  rw [sub_eq_add_neg]
  cases J with
  | zero =>
      change y = 0 at hy
      rw [hy, neg_zero, add_zero]
      exact hx
  | pos c d => exact siMem_add hx (siMem_neg hy)
  | neg c d => exact siMem_add hx (siMem_neg hy)
  | mix c d => exact siMem_add hx (siMem_neg hy)

private theorem mul_lo_bound {n : Nat} {z : ℝ} (h : (n : ℝ) ≤ z * ((pSNat56 : ℝ) * (pSNat56 : ℝ))) :
    ((Nat.shiftRight n 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ z := by
  have hpS := pSNat56_pos_R
  have h1 := div_le_div_of_nonneg_right (nat_shiftRight56_le n) (le_of_lt hpS)
  have h2 : (n : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ z :=
    (div_le_iff₀ (mul_pos hpS hpS)).mpr h
  have hrw : (n : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = (n : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) :=
    by ring
  linarith

private theorem mul_hi_bound {n : Nat} {z : ℝ} (h : z * ((pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ (n : ℝ)) :
    z ≤ ((Nat.shiftRight n 56 + 1 : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have h1 := div_le_div_of_nonneg_right (nat_div_le_shiftRight56_add_one n) (le_of_lt hpS)
  have h2 : z ≤ (n : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) :=
    (le_div_iff₀ (mul_pos hpS hpS)).mpr h
  have hrw : (n : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = (n : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) :=
    by ring
  linarith

private theorem mul_neg_lo_bound {n : Nat} {z : ℝ} (h : -(n : ℝ) ≤ z * ((pSNat56 : ℝ) * (pSNat56 :
  ℝ))) :
    -((Nat.shiftRight n 56 + 1 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ z := by
  have h1 : (-z) * ((pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ (n : ℝ) := by linarith
  have := mul_hi_bound h1
  rw [neg_div]; linarith

private theorem mul_neg_hi_bound {n : Nat} {z : ℝ} (h : z * ((pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ -(n :
  ℝ)) :
    z ≤ -((Nat.shiftRight n 56 : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have h1 : (n : ℝ) ≤ (-z) * ((pSNat56 : ℝ) * (pSNat56 : ℝ)) := by linarith
  have := mul_lo_bound h1
  rw [neg_div]; linarith

theorem siMem_mul56 {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siMul56 I J) (x * y) := by
  have hpS := pSNat56_pos_R
  have hprod : x * y * ((pSNat56 : ℝ) * (pSNat56 : ℝ)) = (x * (pSNat56 : ℝ)) * (y * (pSNat56 : ℝ))
    := by ring
  cases I with
  | zero =>
      change x = 0 at hx
      rw [hx, zero_mul]
      exact siMem_zero
  | pos a b =>
      have hxS : (a : ℝ) ≤ x * (pSNat56 : ℝ) ∧ x * (pSNat56 : ℝ) ≤ (b : ℝ) :=
        ⟨(div_le_iff₀ hpS).mp hx.1, (le_div_iff₀ hpS).mp hx.2⟩
      have hx0 : 0 ≤ x * (pSNat56 : ℝ) := le_trans (Nat.cast_nonneg a) hxS.1
      cases J with
      | zero =>
          change y = 0 at hy
          rw [hy, mul_zero]
          exact siMem_zero
      | pos c d =>
          have hyS : (c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ (d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          refine ⟨mul_lo_bound ?_, mul_hi_bound ?_⟩
          · push_cast
            rw [hprod]
            exact mul_le_mul hxS.1 hyS.1 (Nat.cast_nonneg c) hx0
          · push_cast
            rw [hprod]
            exact mul_le_mul hxS.2 hyS.2 (le_trans (Nat.cast_nonneg c) hyS.1) (le_trans hx0 hxS.2)
      | neg c d =>
          have hyS : -(c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ -(d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have h1 : (x * (pSNat56 : ℝ)) * (-(y * (pSNat56 : ℝ))) ≤ (b : ℝ) * (c : ℝ) :=
            mul_le_mul hxS.2 (by linarith [hyS.1]) (by linarith [hyS.2, Nat.cast_nonneg (α := ℝ) d])
              (le_trans hx0 hxS.2)
          have h2 : (a : ℝ) * (d : ℝ) ≤ (x * (pSNat56 : ℝ)) * (-(y * (pSNat56 : ℝ))) :=
            mul_le_mul hxS.1 (by linarith [hyS.2]) (Nat.cast_nonneg d) hx0
          exact ⟨mul_neg_lo_bound (by push_cast; rw [hprod]; linarith),
                 mul_neg_hi_bound (by push_cast; rw [hprod]; linarith)⟩
      | mix c d =>
          have hyS : -(c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ (d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have hlo : -((b : ℝ) * (c : ℝ)) ≤ (x * (pSNat56 : ℝ)) * (y * (pSNat56 : ℝ)) :=
            le_trans (by linarith [mul_le_mul_of_nonneg_right hxS.2 (Nat.cast_nonneg c)])
              (mul_le_mul_of_nonneg_left hyS.1 hx0)
          have hhi : (x * (pSNat56 : ℝ)) * (y * (pSNat56 : ℝ)) ≤ (b : ℝ) * (d : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hyS.2 hx0)
              (mul_le_mul_of_nonneg_right hxS.2 (Nat.cast_nonneg d))
          exact ⟨mul_neg_lo_bound (by push_cast; rw [hprod]; exact hlo),
                 mul_hi_bound (by push_cast; rw [hprod]; exact hhi)⟩
  | neg a b =>
      have hxS : -(a : ℝ) ≤ x * (pSNat56 : ℝ) ∧ x * (pSNat56 : ℝ) ≤ -(b : ℝ) :=
        ⟨(div_le_iff₀ hpS).mp hx.1, (le_div_iff₀ hpS).mp hx.2⟩
      have hnx0 : 0 ≤ -(x * (pSNat56 : ℝ)) := by linarith [hxS.2, Nat.cast_nonneg (α := ℝ) b]
      cases J with
      | zero =>
          change y = 0 at hy
          rw [hy, mul_zero]
          exact siMem_zero
      | pos c d =>
          have hyS : (c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ (d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have h1 : (-(x * (pSNat56 : ℝ))) * (y * (pSNat56 : ℝ)) ≤ (a : ℝ) * (d : ℝ) :=
            mul_le_mul (by linarith [hxS.1]) hyS.2 (le_trans (Nat.cast_nonneg c) hyS.1)
              (Nat.cast_nonneg a)
          have h2 : (b : ℝ) * (c : ℝ) ≤ (-(x * (pSNat56 : ℝ))) * (y * (pSNat56 : ℝ)) :=
            mul_le_mul (by linarith [hxS.2]) hyS.1 (Nat.cast_nonneg c) hnx0
          exact ⟨mul_neg_lo_bound (by push_cast; rw [hprod]; linarith),
                 mul_neg_hi_bound (by push_cast; rw [hprod]; linarith)⟩
      | neg c d =>
          have hyS : -(c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ -(d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have h1 : (b : ℝ) * (d : ℝ) ≤ (-(x * (pSNat56 : ℝ))) * (-(y * (pSNat56 : ℝ))) :=
            mul_le_mul (by linarith [hxS.2]) (by linarith [hyS.2]) (Nat.cast_nonneg d) hnx0
          have h2 : (-(x * (pSNat56 : ℝ))) * (-(y * (pSNat56 : ℝ))) ≤ (a : ℝ) * (c : ℝ) :=
            mul_le_mul (by linarith [hxS.1]) (by linarith [hyS.1])
              (by linarith [hyS.2, Nat.cast_nonneg (α := ℝ) d]) (Nat.cast_nonneg a)
          exact ⟨mul_lo_bound (by push_cast; rw [hprod]; linarith),
                 mul_hi_bound (by push_cast; rw [hprod]; linarith)⟩
      | mix c d =>
          have hyS : -(c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ (d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have hlo : (-(x * (pSNat56 : ℝ))) * (y * (pSNat56 : ℝ)) ≤ (a : ℝ) * (d : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hyS.2 hnx0)
              (mul_le_mul_of_nonneg_right (by linarith [hxS.1]) (Nat.cast_nonneg d))
          have hhi : -((a : ℝ) * (c : ℝ)) ≤ (-(x * (pSNat56 : ℝ))) * (y * (pSNat56 : ℝ)) :=
            le_trans (by linarith [mul_le_mul_of_nonneg_right (show -(x * (pSNat56 : ℝ)) ≤ (a : ℝ)
              by linarith [hxS.1]) (Nat.cast_nonneg c)])
              (mul_le_mul_of_nonneg_left hyS.1 hnx0)
          exact ⟨mul_neg_lo_bound (by push_cast; rw [hprod]; linarith),
                 mul_hi_bound (by push_cast; rw [hprod]; linarith)⟩
  | mix a b =>
      have hxS : -(a : ℝ) ≤ x * (pSNat56 : ℝ) ∧ x * (pSNat56 : ℝ) ≤ (b : ℝ) :=
        ⟨(div_le_iff₀ hpS).mp hx.1, (le_div_iff₀ hpS).mp hx.2⟩
      cases J with
      | zero =>
          change y = 0 at hy
          rw [hy, mul_zero]
          exact siMem_zero
      | pos c d =>
          have hyS : (c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ (d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have hy0 : 0 ≤ y * (pSNat56 : ℝ) := le_trans (Nat.cast_nonneg c) hyS.1
          have hlo : -((a : ℝ) * (d : ℝ)) ≤ (x * (pSNat56 : ℝ)) * (y * (pSNat56 : ℝ)) :=
            le_trans (by linarith [mul_le_mul_of_nonneg_left hyS.2 (Nat.cast_nonneg a)])
              (mul_le_mul_of_nonneg_right hxS.1 hy0)
          have hhi : (x * (pSNat56 : ℝ)) * (y * (pSNat56 : ℝ)) ≤ (b : ℝ) * (d : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hxS.2 hy0)
              (mul_le_mul_of_nonneg_left hyS.2 (Nat.cast_nonneg b))
          exact ⟨mul_neg_lo_bound (by push_cast; rw [hprod]; exact hlo),
                 mul_hi_bound (by push_cast; rw [hprod]; exact hhi)⟩
      | neg c d =>
          have hyS : -(c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ -(d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          have hny0 : 0 ≤ -(y * (pSNat56 : ℝ)) := by linarith [hyS.2, Nat.cast_nonneg (α := ℝ) d]
          have hlo : (x * (pSNat56 : ℝ)) * (-(y * (pSNat56 : ℝ))) ≤ (b : ℝ) * (c : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hxS.2 hny0)
              (mul_le_mul_of_nonneg_left (by linarith [hyS.1]) (Nat.cast_nonneg b))
          have hhi : -((a : ℝ) * (c : ℝ)) ≤ (x * (pSNat56 : ℝ)) * (-(y * (pSNat56 : ℝ))) :=
            le_trans (by linarith [mul_le_mul_of_nonneg_left (show -(y * (pSNat56 : ℝ)) ≤ (c : ℝ) by
              linarith [hyS.1]) (Nat.cast_nonneg a)])
              (mul_le_mul_of_nonneg_right hxS.1 hny0)
          exact ⟨mul_neg_lo_bound (by push_cast; rw [hprod]; linarith),
                 mul_hi_bound (by push_cast; rw [hprod]; linarith)⟩
      | mix c d =>
          have hyS : -(c : ℝ) ≤ y * (pSNat56 : ℝ) ∧ y * (pSNat56 : ℝ) ≤ (d : ℝ) :=
            ⟨(div_le_iff₀ hpS).mp hy.1, (le_div_iff₀ hpS).mp hy.2⟩
          unfold siMul56 siMulM56; dsimp only; unfold siMem
          have hlo_base : min (-((a : ℝ) * (d : ℝ))) (-((b : ℝ) * (c : ℝ))) ≤ (x * (pSNat56 : ℝ)) *
            (y * (pSNat56 : ℝ)) := by
            by_cases hs : 0 ≤ x * (pSNat56 : ℝ)
            · refine le_trans (min_le_right _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left hyS.1 hs))
              linarith [mul_le_mul_of_nonneg_right hxS.2 (Nat.cast_nonneg c)]
            · refine le_trans (min_le_left _ _) (le_trans ?_ (mul_le_mul_of_nonpos_left hyS.2
              (le_of_not_ge hs)))
              linarith [mul_le_mul_of_nonneg_right hxS.1 (Nat.cast_nonneg d)]
          have hhi_base : (x * (pSNat56 : ℝ)) * (y * (pSNat56 : ℝ)) ≤ max ((a : ℝ) * (c : ℝ)) ((b :
            ℝ) * (d : ℝ)) := by
            by_cases hs : 0 ≤ x * (pSNat56 : ℝ)
            · refine le_trans (mul_le_mul_of_nonneg_left hyS.2 hs) (le_trans ?_ (le_max_right _ _))
              exact mul_le_mul_of_nonneg_right hxS.2 (Nat.cast_nonneg d)
            · refine le_trans (mul_le_mul_of_nonpos_left hyS.1 (le_of_not_ge hs)) (le_trans ?_
              (le_max_left _ _))
              linarith [mul_le_mul_of_nonneg_right hxS.1 (Nat.cast_nonneg c)]
          constructor
          · apply mul_neg_lo_bound; rw [hprod]
            split
            · rename_i hle
              have hR : (a : ℝ) * (d : ℝ) ≤ (b : ℝ) * (c : ℝ) := by exact_mod_cast hle
              push_cast; exact le_trans (by rw [min_eq_right (by linarith)]) hlo_base
            · rename_i hgt
              have hR : (b : ℝ) * (c : ℝ) ≤ (a : ℝ) * (d : ℝ) := by exact_mod_cast le_of_not_ge hgt
              push_cast; exact le_trans (by rw [min_eq_left (by linarith)]) hlo_base
          · apply mul_hi_bound; rw [hprod]
            split
            · rename_i hle
              have hR : (a : ℝ) * (c : ℝ) ≤ (b : ℝ) * (d : ℝ) := by exact_mod_cast hle
              push_cast; exact le_trans hhi_base (by rw [max_eq_right hR])
            · rename_i hgt
              have hR : (b : ℝ) * (d : ℝ) ≤ (a : ℝ) * (c : ℝ) := by exact_mod_cast le_of_not_ge hgt
              push_cast; exact le_trans hhi_base (by rw [max_eq_left hR])

private theorem siPackQR56_zero (qd : Nat) : siPackQR56 ⟨Int.ofNat 0, qd⟩ = .zero := rfl
private theorem siPackQR56_pos0 (n' : Nat) :
    siPackQR56 ⟨Int.ofNat (Nat.succ n'), 0⟩ = .pos (Nat.succ n' * 2 ^ 56) (Nat.succ n' * 2 ^ 56) :=
      by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]
private theorem siPackQR56_posS (n' d' : Nat) :
    siPackQR56 ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ =
      let num := Nat.succ n' * 2 ^ 56
      let den := Nat.succ d' + 1
      let q0 := num / den
      .pos q0 (if num % den == 0 then q0 else q0 + 1) := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]
private theorem siPackQR56_neg0 (n : Nat) :
    siPackQR56 ⟨Int.negSucc n, 0⟩ = .neg ((n + 1) * 2 ^ 56) ((n + 1) * 2 ^ 56) := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]
private theorem siPackQR56_negS (n d' : Nat) :
    siPackQR56 ⟨Int.negSucc n, Nat.succ d'⟩ =
      let num := (n + 1) * 2 ^ 56
      let den := Nat.succ d' + 1
      let q0 := num / den
      .neg (if num % den == 0 then q0 else q0 + 1) q0 := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRUpNat56_zero (qd : Nat) : packQRUpNat56 ⟨Int.ofNat 0, qd⟩ = 0 := rfl
private theorem packQRUpNat56_pos0 (n' : Nat) :
    packQRUpNat56 ⟨Int.ofNat (Nat.succ n'), 0⟩ = Nat.succ n' * 2 ^ 56 := by
  unfold packQRUpNat56; simp only [nat_shiftLeft_eq_mul_pow]
private theorem packQRUpNat56_posS (n' d' : Nat) :
    packQRUpNat56 ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ = natCeilDiv (Nat.succ n' * 2 ^ 56)
      (Nat.succ d' + 1) := by
  unfold packQRUpNat56; simp only [nat_shiftLeft_eq_mul_pow]
private theorem packQRUpNat56_neg (n qd : Nat) : packQRUpNat56 ⟨Int.negSucc n, qd⟩ = 0 := rfl

theorem siMem_packQR56 (q : QR) : siMem (siPackQR56 q) (qrToQ q : ℝ) := by
  have hpS := pSNat56_pos_R
  have h256 : ((2 ^ 56 : Nat) : ℝ) = (pSNat56 : ℝ) := by rw [← pSNat56_eq_pow]
  have hqR : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by unfold qrToQ; push_cast; rfl
  rcases q with ⟨qn, qd⟩
  rw [hqR]
  have hpos_div : ∀ (m d' : Nat),
      let den := Nat.succ d' + 1
      let num := m * 2 ^ 56
      let q0 := num / den
      siMem (.pos q0 (if num % den == 0 then q0 else q0 + 1)) ((m : ℝ) / (((Nat.succ d' : Nat) : ℝ)
        + 1)) := by
    intro m d'
    set den := Nat.succ d' + 1
    set num := m * 2 ^ 56
    have hnumR : (num : ℝ) = (m : ℝ) * (pSNat56 : ℝ) := by
      dsimp only [num]; rw [Nat.cast_mul, h256]
    have hdenP : 0 < den := by omega
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hdenP
    have hdcast : ((Nat.succ d' : Nat) : ℝ) + 1 = (den : ℝ) := by push_cast [den]; ring
    dsimp only [siMem]; rw [hdcast]
    have hlo := nat_div_le_R num den hdenP
    rw [hnumR] at hlo
    constructor
    · have := div_le_div_of_nonneg_right hlo (le_of_lt hpS)
      have hrw : (m : ℝ) * (pSNat56 : ℝ) / (den : ℝ) / (pSNat56 : ℝ) = (m : ℝ) / (den : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_gt hdenR]
      linarith
    · split
      · rename_i hmod
        have hdiv : (num / den) * den = num := by
          have h0 : num % den = 0 := by simpa using hmod
          have h1 := Nat.div_add_mod num den
          rw [Nat.mul_comm] at h1; omega
        have hR : ((num / den : Nat) : ℝ) * (den : ℝ) = (m : ℝ) * (pSNat56 : ℝ) := by
          rw [← hnumR]; exact_mod_cast hdiv
        have : (m : ℝ) / (den : ℝ) = ((num / den : Nat) : ℝ) / (pSNat56 : ℝ) := by
          rw [div_eq_div_iff (ne_of_gt hdenR) (ne_of_gt hpS)]; linarith
        linarith
      · have hlt : num < (num / den + 1) * den := by
          have h1 := Nat.div_add_mod num den
          rw [Nat.mul_comm] at h1
          have h2 := Nat.mod_lt num hdenP
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hR : (m : ℝ) * (pSNat56 : ℝ) < ((num / den + 1 : Nat) : ℝ) * (den : ℝ) := by
          rw [← hnumR]; exact_mod_cast hlt
        rw [div_le_div_iff₀ hdenR hpS]; linarith
  cases qn with
  | ofNat n =>
      cases n with
      | zero =>
          rw [siPackQR56_zero]; dsimp only [siMem]
          change ((0 : Int) : ℝ) / ((qd : ℝ) + 1) = 0; simp
      | succ n' =>
          have hmCast : ((Int.ofNat (Nat.succ n') : Int) : ℝ) = ((Nat.succ n' : Nat) : ℝ) := by simp
          dsimp only; rw [hmCast]
          cases qd with
          | zero =>
              rw [siPackQR56_pos0]; dsimp only [siMem]; rw [Nat.cast_mul, h256]
              simp [mul_div_cancel_right₀ _ (ne_of_gt hpS)]
          | succ d' =>
              rw [siPackQR56_posS]; exact hpos_div (Nat.succ n') d'
  | negSucc n =>
      have hnegCast : ((Int.negSucc n : Int) : ℝ) = -((n + 1 : Nat) : ℝ) := by simp
      dsimp only; rw [hnegCast]
      cases qd with
      | zero =>
          rw [siPackQR56_neg0]; dsimp only [siMem]; rw [Nat.cast_mul, h256]
          simp [neg_div, mul_div_cancel_right₀ _ (ne_of_gt hpS)]
      | succ d' =>
          rw [siPackQR56_negS]
          have h := siMem_neg (hpos_div (n + 1) d')
          rw [← neg_div] at h
          exact h

theorem packQRUpNat56_ge (q : QR) :
    (qrToQ q : ℝ) ≤ (packQRUpNat56 q : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have h256 : ((2 ^ 56 : Nat) : ℝ) = (pSNat56 : ℝ) := by rw [← pSNat56_eq_pow]
  have hqR : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by unfold qrToQ; push_cast; rfl
  rcases q with ⟨qn, qd⟩
  rw [hqR]
  cases qn with
  | ofNat n =>
      cases n with
      | zero =>
          rw [packQRUpNat56_zero]
          dsimp only
          change ((0 : Int) : ℝ) / ((qd : ℝ) + 1) ≤ _
          simp
      | succ n' =>
          have hmCast : ((Int.ofNat (Nat.succ n') : Int) : ℝ) = ((Nat.succ n' : Nat) : ℝ) := by simp
          dsimp only; rw [hmCast]
          cases qd with
          | zero =>
              rw [packQRUpNat56_pos0, Nat.cast_mul, h256]; simp [mul_div_cancel_right₀ _ (ne_of_gt
                hpS)]
          | succ d' =>
              rw [packQRUpNat56_posS]
              set den := Nat.succ d' + 1
              have hdenP : 0 < den := by omega
              have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hdenP
              have hdcast : ((Nat.succ d' : Nat) : ℝ) + 1 = (den : ℝ) := by push_cast [den]; ring
              rw [hdcast]
              have hc := nat_div_le_ceilDiv (Nat.succ n' * 2 ^ 56) den hdenP
              rw [Nat.cast_mul, h256] at hc
              have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
              have hrw : ((Nat.succ n' : Nat) : ℝ) * (pSNat56 : ℝ) / (den : ℝ) / (pSNat56 : ℝ) =
                  ((Nat.succ n' : Nat) : ℝ) / (den : ℝ) := by
                field_simp [ne_of_gt hpS, ne_of_gt hdenR]
              linarith
  | negSucc n =>
      rw [packQRUpNat56_neg]
      have hdenR : (0 : ℝ) < (qd : ℝ) + 1 := by positivity
      have hneg : ((Int.negSucc n : Int) : ℝ) ≤ 0 := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
      have : ((Int.negSucc n : Int) : ℝ) / ((qd : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg
        (le_of_lt hdenR)
      simpa using this

theorem siMem_invPos56 {I U : SI} {v : ℝ} (hok : siInvPos56 I = some U) (hv : siMem I v) :
    0 < v ∧ siMem U v⁻¹ := by
  have hpS := pSNat56_pos_R
  cases I with
  | pos l h =>
      cases l with
      | zero => simp [siInvPos56] at hok
      | succ l' =>
          cases h with
          | zero => simp [siInvPos56] at hok
          | succ h' =>
              simp only [siInvPos56, Option.some.injEq] at hok; subst hok
              have hlP : (0 : ℝ) < ((l' + 1 : Nat) : ℝ) := by positivity
              have hhP : (0 : ℝ) < ((h' + 1 : Nat) : ℝ) := by positivity
              have hvP : 0 < v := lt_of_lt_of_le (div_pos hlP hpS) hv.1
              refine ⟨hvP, ?_, ?_⟩
              · have hf := nat_div_le_R pSSqNat56 (h' + 1) (Nat.succ_pos _)
                rw [pSSqNat56_R] at hf
                have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
                have h2 : (pSNat56 : ℝ) / ((h' + 1 : Nat) : ℝ) ≤ v⁻¹ := by
                  rw [inv_eq_one_div, div_le_div_iff₀ hhP hvP]
                  have := (le_div_iff₀ hpS).mp hv.2; linarith
                have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((h' + 1 : Nat) : ℝ) / (pSNat56 : ℝ) =
                    (pSNat56 : ℝ) / ((h' + 1 : Nat) : ℝ) := by
                  field_simp [ne_of_gt hpS, ne_of_gt hhP]
                linarith
              · have hc := nat_div_le_ceilDiv pSSqNat56 (l' + 1) (Nat.succ_pos _)
                rw [pSSqNat56_R] at hc
                have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
                have h2 : v⁻¹ ≤ (pSNat56 : ℝ) / ((l' + 1 : Nat) : ℝ) := by
                  rw [inv_eq_one_div, div_le_div_iff₀ hvP hlP]
                  have := (div_le_iff₀ hpS).mp hv.1; linarith
                have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((l' + 1 : Nat) : ℝ) / (pSNat56 : ℝ) =
                    (pSNat56 : ℝ) / ((l' + 1 : Nat) : ℝ) := by
                  field_simp [ne_of_gt hpS, ne_of_gt hlP]
                linarith
  | zero | neg _ _ | mix _ _ => simp [siInvPos56] at hok

theorem siMem_inv56 {I U : SI} {v : ℝ} (hok : siInv56 I = some U) (hv : siMem I v) :
    v ≠ 0 ∧ siMem U v⁻¹ := by
  have hpS := pSNat56_pos_R
  cases I with
  | pos l h =>
      have hpos : siInvPos56 (.pos l h) = some U := by
        cases l <;> cases h <;> simp_all [siInv56, siInvPos56]
      obtain ⟨hp, hm⟩ := siMem_invPos56 hpos hv
      exact ⟨ne_of_gt hp, hm⟩
  | neg l h =>
      cases l with
      | zero => simp [siInv56] at hok
      | succ l' =>
          cases h with
          | zero => simp [siInv56] at hok
          | succ h' =>
              simp only [siInv56, Option.some.injEq] at hok; subst hok
              have hlP : (0 : ℝ) < ((l' + 1 : Nat) : ℝ) := by positivity
              have hhP : (0 : ℝ) < ((h' + 1 : Nat) : ℝ) := by positivity
              have hvN : v < 0 := by
                have h2 : v ≤ -(((h' + 1 : Nat) : ℝ)) / (pSNat56 : ℝ) := hv.2
                have : -(((h' + 1 : Nat) : ℝ)) / (pSNat56 : ℝ) < 0 := by
                  rw [neg_div]
                  linarith [div_pos hhP hpS]
                linarith
              refine ⟨ne_of_lt hvN, ?_, ?_⟩
              · have hc := nat_div_le_ceilDiv pSSqNat56 (h' + 1) (Nat.succ_pos _)
                rw [pSSqNat56_R] at hc
                have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
                have h2 : (-v)⁻¹ ≤ (pSNat56 : ℝ) / ((h' + 1 : Nat) : ℝ) := by
                  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hhP]
                  have := (le_div_iff₀ hpS).mp hv.2; linarith
                have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((h' + 1 : Nat) : ℝ) / (pSNat56 : ℝ) =
                    (pSNat56 : ℝ) / ((h' + 1 : Nat) : ℝ) := by
                  field_simp [ne_of_gt hpS, ne_of_gt hhP]
                rw [inv_neg] at h2; rw [neg_div]; linarith
              · have hf := nat_div_le_R pSSqNat56 (l' + 1) (Nat.succ_pos _)
                rw [pSSqNat56_R] at hf
                have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
                have h2 : (pSNat56 : ℝ) / ((l' + 1 : Nat) : ℝ) ≤ (-v)⁻¹ := by
                  rw [inv_eq_one_div, div_le_div_iff₀ hlP (by linarith)]
                  have := (div_le_iff₀ hpS).mp hv.1; linarith
                have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((l' + 1 : Nat) : ℝ) / (pSNat56 : ℝ) =
                    (pSNat56 : ℝ) / ((l' + 1 : Nat) : ℝ) := by
                  field_simp [ne_of_gt hpS, ne_of_gt hlP]
                rw [inv_neg] at h2; rw [neg_div]; linarith
  | zero | mix _ _ => simp [siInv56] at hok

private theorem siSqrtBr56_check_sound {il ih sLo sHi : Nat} {U : SI} {v : ℝ}
    (hilPos : 0 < il) (hv : siMem (.pos il ih) v)
    (hsLoSq : sLo * sLo ≤ Nat.shiftLeft il 56) (hsHiSq : Nat.shiftLeft ih 56 ≤ sHi * sHi)
    (hU : U = .pos sLo sHi) : 0 < v ∧ siMem U (Real.sqrt v) := by
  subst hU
  have hpS := pSNat56_pos_R
  have hvP : 0 < v := lt_of_lt_of_le (div_pos (by exact_mod_cast hilPos) hpS) hv.1
  have hsLoSqR : (sLo : ℝ) * (sLo : ℝ) ≤ (il : ℝ) * (pSNat56 : ℝ) := by
    have h1 : ((sLo * sLo : Nat) : ℝ) ≤ ((Nat.shiftLeft il 56 : Nat) : ℝ) := Nat.cast_le.mpr hsLoSq
    rw [Nat.cast_mul, nat_shiftLeft56_R] at h1; exact h1
  have hsHiSqR : (ih : ℝ) * (pSNat56 : ℝ) ≤ (sHi : ℝ) * (sHi : ℝ) := by
    have h1 : ((Nat.shiftLeft ih 56 : Nat) : ℝ) ≤ ((sHi * sHi : Nat) : ℝ) := Nat.cast_le.mpr hsHiSq
    rw [Nat.cast_mul, nat_shiftLeft56_R] at h1; exact h1
  clear hsLoSq hsHiSq
  refine ⟨hvP, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    have hsq : ((sLo : ℝ) / (pSNat56 : ℝ)) * ((sLo : ℝ) / (pSNat56 : ℝ)) ≤ (il : ℝ) / (pSNat56 : ℝ)
      := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hpS hpS) hpS]
      linarith only [mul_le_mul_of_nonneg_right hsLoSqR hpS.le]
    rw [sq]; exact le_trans hsq hv.1
  · apply (Real.sqrt_le_left (by positivity)).mpr
    have hsq : (ih : ℝ) / (pSNat56 : ℝ) ≤ ((sHi : ℝ) / (pSNat56 : ℝ)) * ((sHi : ℝ) / (pSNat56 : ℝ))
      := by
      rw [div_mul_div_comm, div_le_div_iff₀ hpS (mul_pos hpS hpS)]
      linarith only [mul_le_mul_of_nonneg_right hsHiSqR hpS.le]
    rw [sq]; exact le_trans hv.2 hsq

theorem siMem_sqrtBr56 {I U : SI} {lo hi : QR} {v : ℝ}
    (hok : siSqrtBr56 I lo hi = some U) (hv : siMem I v) :
    0 < v ∧ siMem U (Real.sqrt v) := by
  cases I with
  | zero | neg _ _ | mix _ _ => simp [siSqrtBr56] at hok
  | pos il ih =>
      dsimp (config := { zeta := false }) only [siSqrtBr56] at hok
      split at hok
      · rename_i hpre
        extract_lets at hok
        split at hok
        · rename_i hpost
          injection hok with hU
          simp (config := { zeta := false }) only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
            at hpre hpost
          exact siSqrtBr56_check_sound hpre.1 hv hpost.2.2.1 hpost.2.2.2 hU.symm
        · cases hok
      · cases hok

/-! ## 3. Half-Range `atan` Soundness (`siAtanValue56`, `siAtanFirst56`, `siCapTight56`) -/

private theorem hasDerivAt_pow_div_v2 (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ n / (n : ℝ)) (x ^ (n - 1)) x := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have h := (hasDerivAt_pow n x).div_const (n : ℝ)
  have heq : (n : ℝ) * x ^ (n - 1) / (n : ℝ) = x ^ (n - 1) := mul_div_cancel_left₀ _ hne
  rwa [heq] at h

/-- Key half-range identity: for all `x > -1`, `arctan x = π / 4 - arctan ((1 - x) / (1 + x))`. -/
theorem arctan_eq_pi_div_four_sub {x : ℝ} (hx : -1 < x) :
    Real.arctan x = Real.pi / 4 - Real.arctan ((1 - x) / (1 + x)) := by
  set F : ℝ → ℝ := fun y => Real.arctan y + Real.arctan ((1 - y) / (1 + y))
  have hderiv : ∀ y ∈ Set.Ioi (-1 : ℝ), deriv F y = 0 := by
    intro y hy
    have h1y : (0 : ℝ) < 1 + y := by linarith [Set.mem_Ioi.mp hy]
    have h1yne : (1 : ℝ) + y ≠ 0 := ne_of_gt h1y
    have hfrac : HasDerivAt (fun t : ℝ => (1 - t) / (1 + t)) (-2 / (1 + y) ^ 2) y := by
      have hnum : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) y :=
        (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
      have hden : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) (0 + 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
      have hd := hnum.div hden h1yne
      have heq : ((0 - 1) * (1 + y) - (1 - y) * (0 + 1)) / (1 + y) ^ 2 = -2 / (1 + y) ^ 2 := by ring
      rwa [heq] at hd
    have hcomp := (Real.hasDerivAt_arctan ((1 - y) / (1 + y))).comp y hfrac
    have hsum := (Real.hasDerivAt_arctan y).add hcomp
    have hdF := hsum.deriv
    change deriv F y = _ at hdF
    rw [hdF]
    have hden2 : (1 : ℝ) + ((1 - y) / (1 + y)) ^ 2 = 2 * (1 + y ^ 2) / (1 + y) ^ 2 := by
      field_simp [h1yne]; ring
    rw [hden2]
    have hpos2 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    field_simp [h1yne, hpos2]; ring
  have hconst : F x = F 1 := by
    have hdiff : DifferentiableOn ℝ F (Set.Ioi (-1 : ℝ)) := by
      intro y hy
      have h1yne : (1 : ℝ) + y ≠ 0 := by linarith [Set.mem_Ioi.mp hy]
      have h1 : DifferentiableAt ℝ Real.arctan y := Real.differentiable_arctan y
      have h2 : DifferentiableAt ℝ (fun t => Real.arctan ((1 - t) / (1 + t))) y :=
        (Real.differentiable_arctan _).comp y
          (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).div
           ((differentiableAt_const (1 : ℝ)).add differentiableAt_id) h1yne)
      exact (h1.add h2).differentiableWithinAt
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (-1 : ℝ)).isPreconnected
      hdiff hderiv (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (by norm_num))
  have hF1 : F 1 = Real.pi / 4 := by
    simp [F, Real.arctan_one]
  rw [hF1] at hconst
  dsimp only [F] at hconst
  linarith

theorem arctan_eq_pi_div_four_add {x : ℝ} (hx : -1 < x) :
    Real.arctan x = Real.pi / 4 + Real.arctan ((x - 1) / (x + 1)) := by
  have h := arctan_eq_pi_div_four_sub hx
  have heq : (1 - x) / (1 + x) = -((x - 1) / (x + 1)) := by ring
  rw [heq, Real.arctan_neg] at h
  linarith

private noncomputable def atanPolyR : Nat → Nat → ℝ → ℝ
  | 0, _, _ => 0
  | m + 1, k, u => (1 : ℝ) / ((2 * k + 1 : Nat) : ℝ) - u * atanPolyR m (k + 1) u

private theorem atanPolyR_nonneg : ∀ (p k : Nat) {u : ℝ}, 0 ≤ u → u ≤ 1 →
    0 ≤ atanPolyR (2 * p) k u
  | 0, _, _, _, _ => by simp [atanPolyR]
  | p + 1, k, u, hu0, hu1 => by
      have hrw : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      rw [hrw]
      simp only [atanPolyR]
      have ih := atanPolyR_nonneg p (k + 2) hu0 hu1
      have h1 : (0 : ℝ) < (2 * k + 1 : Nat) := by positivity
      have h2 : (0 : ℝ) < (2 * (k + 1) + 1 : Nat) := by positivity
      have hle : (1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) ≤ (1 : ℝ) / ((2 * k + 1 : Nat) : ℝ) :=
        one_div_le_one_div_of_le h1 (by push_cast; linarith)
      have hmul : u * ((1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ)) ≤ (1 : ℝ) / ((2 * k + 1 : Nat) : ℝ)
        :=
        le_trans (mul_le_of_le_one_left (div_nonneg zero_le_one (le_of_lt h2)) hu1) hle
      have hterm : 0 ≤ u * (u * atanPolyR (2 * p) (k + 2) u) := mul_nonneg hu0 (mul_nonneg hu0 ih)
      rw [mul_sub]; linarith only [hmul, hterm]

private theorem atanCoefLo56_le (k : Nat) (hk : k < 10) :
    (atanCoefLo56 k : ℝ) / (pSNat56 : ℝ) ≤ (1 : ℝ) / ((2 * k + 1 : Nat) : ℝ) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => norm_num [atanCoefLo56, pSNat56]
  | _ + 10 => omega

private theorem atanCoefHi56_ge (k : Nat) (hk : k < 10) :
    (1 : ℝ) / ((2 * k + 1 : Nat) : ℝ) ≤ (atanCoefHi56 k : ℝ) / (pSNat56 : ℝ) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => norm_num [atanCoefHi56, pSNat56]
  | _ + 10 => omega

private theorem atanPolyLo56_le {uLo uHi : Nat} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlo : (uLo : ℝ) / (pSNat56 : ℝ) ≤ u) (hhi : u ≤ (uHi : ℝ) / (pSNat56 : ℝ)) :
    ∀ (pairs k : Nat), k + 2 * pairs ≤ 10 →
      (atanPolyLo56 uLo uHi pairs k : ℝ) / (pSNat56 : ℝ) ≤ atanPolyR (2 * pairs) k u
  | 0, _, _ => by simp [atanPolyLo56, atanPolyR]
  | pairs + 1, k, hbound => by
      have hpS := pSNat56_pos_R
      have hrw : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
      rw [hrw]
      unfold atanPolyLo56; dsimp only
      split
      · rename_i hsub
        simp only [atanPolyR]
        have ih := atanPolyLo56_le hu0 hu1 hlo hhi pairs (k + 2) (by omega)
        set restLo := atanPolyLo56 uLo uHi pairs (k + 2)
        have hhi1_ge : (1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) - u * atanPolyR (2 * pairs) (k + 2) u
          ≤
            ((atanCoefHi56 (k + 1) - Nat.shiftRight (uLo * restLo) 56 : Nat) : ℝ) / (pSNat56 : ℝ) :=
              by
          have hc := atanCoefHi56_ge (k + 1) (by omega)
          have hsh := div_le_div_of_nonneg_right (nat_shiftRight56_le (uLo * restLo)) (le_of_lt hpS)
          push_cast at hsh
          have hrw2 : (uLo : ℝ) * (restLo : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
              ((uLo : ℝ) / (pSNat56 : ℝ)) * ((restLo : ℝ) / (pSNat56 : ℝ)) := by ring
          have hprod : ((uLo : ℝ) / (pSNat56 : ℝ)) * ((restLo : ℝ) / (pSNat56 : ℝ)) ≤
              u * atanPolyR (2 * pairs) (k + 2) u :=
            mul_le_mul hlo ih (by positivity) hu0
          have hnsub : (atanCoefHi56 (k + 1) : ℝ) - ((Nat.shiftRight (uLo * restLo) 56 : Nat) : ℝ) ≤
              ((atanCoefHi56 (k + 1) - Nat.shiftRight (uLo * restLo) 56 : Nat) : ℝ) := by
            by_cases hle : Nat.shiftRight (uLo * restLo) 56 ≤ atanCoefHi56 (k + 1)
            · rw [Nat.cast_sub hle]
            · have h0 : atanCoefHi56 (k + 1) - Nat.shiftRight (uLo * restLo) 56 = 0 :=
              Nat.sub_eq_zero_of_le (le_of_not_ge hle)
              rw [h0, Nat.cast_zero]
              have : (atanCoefHi56 (k + 1) : ℝ) ≤ ((Nat.shiftRight (uLo * restLo) 56 : Nat) : ℝ) :=
                by
                exact_mod_cast le_of_not_ge hle
              linarith
          have hndiv := div_le_div_of_nonneg_right hnsub (le_of_lt hpS)
          rw [sub_div] at hndiv
          linarith
        set hi1 := atanCoefHi56 (k + 1) - Nat.shiftRight (uLo * restLo) 56
        have hprod_ge : u * ((1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) - u * atanPolyR (2 * pairs) (k
          + 2) u) ≤
            (natCeilShift56 (uHi * hi1) : ℝ) / (pSNat56 : ℝ) := by
          have h1 : u * ((1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) - u * atanPolyR (2 * pairs) (k + 2)
            u) ≤
              ((uHi : ℝ) / (pSNat56 : ℝ)) * ((hi1 : ℝ) / (pSNat56 : ℝ)) := by
            have h2 := mul_le_mul_of_nonneg_left hhi1_ge hu0
            have h3 := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (hi1 : ℝ) /
              (pSNat56 : ℝ))
            linarith
          have hce := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (uHi * hi1)) (le_of_lt hpS)
          push_cast at hce
          have hrw2 : (uHi : ℝ) * (hi1 : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
              ((uHi : ℝ) / (pSNat56 : ℝ)) * ((hi1 : ℝ) / (pSNat56 : ℝ)) := by ring
          linarith
        have hcLo := atanCoefLo56_le k (by omega)
        rw [Nat.cast_sub hsub, sub_div]
        linarith
      · rw [Nat.cast_zero, zero_div, ← hrw]
        exact atanPolyR_nonneg (pairs + 1) k hu0 hu1

private theorem atanPolyHi56_ge {uLo uHi : Nat} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlo : (uLo : ℝ) / (pSNat56 : ℝ) ≤ u) (hhi : u ≤ (uHi : ℝ) / (pSNat56 : ℝ)) :
    ∀ (pairs k : Nat), k + 2 * pairs < 10 →
      atanPolyR (2 * pairs + 1) k u ≤ (atanPolyHi56 uLo uHi pairs k : ℝ) / (pSNat56 : ℝ)
  | 0, k, hbound => by
      simp only [atanPolyHi56, atanPolyR, mul_zero, sub_zero]
      exact atanCoefHi56_ge k (by omega)
  | pairs + 1, k, hbound => by
      have hpS := pSNat56_pos_R
      have hrw : 2 * (pairs + 1) + 1 = (2 * pairs + 2) + 1 := by omega
      rw [hrw]
      unfold atanPolyHi56; dsimp only
      simp only [atanPolyR]
      have ih := atanPolyHi56_ge hu0 hu1 hlo hhi pairs (k + 2) (by omega)
      set restHi := atanPolyHi56 uLo uHi pairs (k + 2)
      set prodHi := natCeilShift56 (uHi * restHi)
      set cLo1 := atanCoefLo56 (k + 1)
      set lo1 := if prodHi ≤ cLo1 then cLo1 - prodHi else 0
      have hlo1_le : (lo1 : ℝ) / (pSNat56 : ℝ) ≤
          (1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) - u * atanPolyR (2 * pairs + 1) (k + 2) u := by
        dsimp only [lo1]
        split
        · rename_i hle
          have hc1 := atanCoefLo56_le (k + 1) (by omega)
          have hce := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (uHi * restHi)) (le_of_lt
            hpS)
          push_cast at hce
          have hrw2 : (uHi : ℝ) * (restHi : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
              ((uHi : ℝ) / (pSNat56 : ℝ)) * ((restHi : ℝ) / (pSNat56 : ℝ)) := by ring
          have hprod : u * atanPolyR (2 * pairs + 1) (k + 2) u ≤
              ((uHi : ℝ) / (pSNat56 : ℝ)) * ((restHi : ℝ) / (pSNat56 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left ih hu0
            have h2 := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (restHi : ℝ) /
              (pSNat56 : ℝ))
            linarith
          rw [Nat.cast_sub hle, sub_div]
          linarith
        · rw [Nat.cast_zero, zero_div]
          have hnn := atanPolyR_nonneg (pairs + 1) (k + 1) hu0 hu1
          have hrw3 : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
          rw [hrw3] at hnn
          simpa only [atanPolyR] using hnn
      have hsh := div_le_div_of_nonneg_right (nat_shiftRight56_le (uLo * lo1)) (le_of_lt hpS)
      push_cast at hsh
      have hrw2 : (uLo : ℝ) * (lo1 : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
          ((uLo : ℝ) / (pSNat56 : ℝ)) * ((lo1 : ℝ) / (pSNat56 : ℝ)) := by ring
      have hprod_le : ((uLo : ℝ) / (pSNat56 : ℝ)) * ((lo1 : ℝ) / (pSNat56 : ℝ)) ≤
          u * ((1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) - u * atanPolyR (2 * pairs + 1) (k + 2) u) :=
        mul_le_mul hlo hlo1_le (by positivity) hu0
      have hc := atanCoefHi56_ge k (by omega)
      have hnsub : (atanCoefHi56 k : ℝ) - ((Nat.shiftRight (uLo * lo1) 56 : Nat) : ℝ) ≤
          ((atanCoefHi56 k - Nat.shiftRight (uLo * lo1) 56 : Nat) : ℝ) := by
        by_cases hle : Nat.shiftRight (uLo * lo1) 56 ≤ atanCoefHi56 k
        · rw [Nat.cast_sub hle]
        · have h0 : atanCoefHi56 k - Nat.shiftRight (uLo * lo1) 56 = 0 :=
            Nat.sub_eq_zero_of_le (le_of_not_ge hle)
          rw [h0, Nat.cast_zero]
          have : (atanCoefHi56 k : ℝ) ≤ ((Nat.shiftRight (uLo * lo1) 56 : Nat) : ℝ) := by
            exact_mod_cast le_of_not_ge hle
          linarith
      have hndiv := div_le_div_of_nonneg_right hnsub (le_of_lt hpS)
      rw [sub_div] at hndiv
      change (1 : ℝ) / ((2 * k + 1 : Nat) : ℝ) -
          u * ((1 : ℝ) / ((2 * (k + 1) + 1 : Nat) : ℝ) - u * atanPolyR (2 * pairs + 1) (k + 2) u) ≤
          ((atanCoefHi56 k - Nat.shiftRight (uLo * lo1) 56 : Nat) : ℝ) / (pSNat56 : ℝ)
      linarith

private theorem nonneg_of_deriv_nonneg_v2 {f : ℝ → ℝ} (hC : Continuous f)
    (hD : Differentiable ℝ f) (h0 : f 0 = 0) (hd : ∀ x : ℝ, 0 ≤ deriv f x)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn hD.differentiableOn (fun x _ => hd x)
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rw [h0] at h; exact h

private theorem s_mul_atanPoly10_le_arctan {s : ℝ} (hs : 0 ≤ s) :
    s * atanPolyR 10 0 (s * s) ≤ Real.arctan s := by
  set p : ℝ → ℝ := fun y => y * atanPolyR 10 0 (y * y)
  have hp_eq : ∀ y : ℝ, p y =
      y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9 -
      y ^ 11 / 11 + y ^ 13 / 13 - y ^ 15 / 15 + y ^ 17 / 17 - y ^ 19 / 19 := by
    intro y; simp only [p, atanPolyR]; norm_num; ring
  have hdiff : Differentiable ℝ p := by
    have : p = fun y => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9 -
        y ^ 11 / 11 + y ^ 13 / 13 - y ^ 15 / 15 + y ^ 17 / 17 - y ^ 19 / 19 := funext hp_eq
    rw [this]; fun_prop
  have hder : ∀ x : ℝ, deriv (fun y => Real.arctan y - p y) x = x ^ 20 / (1 + x ^ 2) := by
    intro x
    have h := ((((((((((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
      (hasDerivAt_pow_div_v2 3 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 5 (by norm_num) x)).add
      (hasDerivAt_pow_div_v2 7 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 9 (by norm_num) x)).add
      (hasDerivAt_pow_div_v2 11 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 13 (by norm_num)
        x)).add
      (hasDerivAt_pow_div_v2 15 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 17 (by norm_num)
        x)).add
      (hasDerivAt_pow_div_v2 19 (by norm_num) x)
    have h' : HasDerivAt (fun y => Real.arctan y - p y) _ x :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp only [hp_eq, id_eq, Pi.add_apply, Pi.sub_apply]; push_cast; ring)
    rw [h'.deriv]
    have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    norm_num; field_simp [hne]; ring
  have key := nonneg_of_deriv_nonneg_v2 (f := fun x => Real.arctan x - p x)
    (Real.continuous_arctan.sub hdiff.continuous) (Real.differentiable_arctan.sub hdiff)
    (by simp [hp_eq]) (fun x => by rw [hder]; positivity) hs
  exact sub_nonneg.mp key

private theorem arctan_le_s_mul_atanPoly9 {s : ℝ} (hs : 0 ≤ s) :
    Real.arctan s ≤ s * atanPolyR 9 0 (s * s) := by
  set p : ℝ → ℝ := fun y => y * atanPolyR 9 0 (y * y)
  have hp_eq : ∀ y : ℝ, p y =
      y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9 -
      y ^ 11 / 11 + y ^ 13 / 13 - y ^ 15 / 15 + y ^ 17 / 17 := by
    intro y; simp only [p, atanPolyR]; norm_num; ring
  have hdiff : Differentiable ℝ p := by
    have : p = fun y => y - y ^ 3 / 3 + y ^ 5 / 5 - y ^ 7 / 7 + y ^ 9 / 9 -
        y ^ 11 / 11 + y ^ 13 / 13 - y ^ 15 / 15 + y ^ 17 / 17 := funext hp_eq
    rw [this]; fun_prop
  have hder : ∀ x : ℝ, deriv (fun y => p y - Real.arctan y) x = x ^ 18 / (1 + x ^ 2) := by
    intro x
    have h := (((((((((hasDerivAt_id x).sub (hasDerivAt_pow_div_v2 3 (by norm_num) x)).add
      (hasDerivAt_pow_div_v2 5 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 7 (by norm_num) x)).add
      (hasDerivAt_pow_div_v2 9 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 11 (by norm_num) x)).add
      (hasDerivAt_pow_div_v2 13 (by norm_num) x)).sub (hasDerivAt_pow_div_v2 15 (by norm_num)
        x)).add
      (hasDerivAt_pow_div_v2 17 (by norm_num) x)).sub (Real.hasDerivAt_arctan x)
    have h' : HasDerivAt (fun y => p y - Real.arctan y) _ x :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp only [hp_eq, id_eq, Pi.add_apply, Pi.sub_apply]; push_cast; ring)
    rw [h'.deriv]
    have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    norm_num; field_simp [hne]; ring
  have key := nonneg_of_deriv_nonneg_v2 (f := fun x => p x - Real.arctan x)
    (hdiff.continuous.sub Real.continuous_arctan) (hdiff.sub Real.differentiable_arctan)
    (by simp [hp_eq]) (fun x => by rw [hder]; positivity) hs
  exact sub_nonneg.mp key

private theorem atanLoSmall56_le {s : Nat} (hs : s ≤ pSNat56) :
    (atanLoSmall56 s : ℝ) / (pSNat56 : ℝ) ≤ Real.arctan ((s : ℝ) / (pSNat56 : ℝ)) := by
  have hpS := pSNat56_pos_R
  set x : ℝ := (s : ℝ) / (pSNat56 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hpS).mpr (by exact_mod_cast hs)
  have hu0 : 0 ≤ x * x := mul_nonneg hx0 hx0
  have hu1 : x * x ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hx1 hx1 hx0 zero_le_one
  have huLo : ((Nat.shiftRight (s * s) 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ x * x := by
    have h1 := div_le_div_of_nonneg_right (nat_shiftRight56_le (s * s)) (le_of_lt hpS)
    push_cast at h1; dsimp only [x]; have hrw : (s : ℝ) * (s : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      ((s : ℝ) / (pSNat56 : ℝ)) * ((s : ℝ) / (pSNat56 : ℝ)) := by ring
    linarith
  have huHi : x * x ≤ (natCeilShift56 (s * s) : ℝ) / (pSNat56 : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (s * s)) (le_of_lt hpS)
    push_cast at h1; dsimp only [x]; have hrw : (s : ℝ) * (s : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      ((s : ℝ) / (pSNat56 : ℝ)) * ((s : ℝ) / (pSNat56 : ℝ)) := by ring
    linarith
  have hpLo := atanPolyLo56_le hu0 hu1 huLo huHi 5 0 (by omega)
  unfold atanLoSmall56
  have hsh := div_le_div_of_nonneg_right (nat_shiftRight56_le (s * atanPolyLo56 (Nat.shiftRight (s *
    s) 56) (natCeilShift56 (s * s)) 5 0)) (le_of_lt hpS)
  push_cast at hsh
  have hrw : (s : ℝ) * (atanPolyLo56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 5 0 : ℝ) /
    (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      x * ((atanPolyLo56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 5 0 : ℝ) / (pSNat56 :
        ℝ)) := by
    dsimp only [x]; ring
  have hmul : x * ((atanPolyLo56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 5 0 : ℝ) /
    (pSNat56 : ℝ)) ≤
      x * atanPolyR 10 0 (x * x) := mul_le_mul_of_nonneg_left hpLo hx0
  exact le_trans (by linarith) (s_mul_atanPoly10_le_arctan hx0)

private theorem atanHiSmall56_ge {s : Nat} (hs : s ≤ pSNat56) :
    Real.arctan ((s : ℝ) / (pSNat56 : ℝ)) ≤ (atanHiSmall56 s : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  set x : ℝ := (s : ℝ) / (pSNat56 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hpS).mpr (by exact_mod_cast hs)
  have hu0 : 0 ≤ x * x := mul_nonneg hx0 hx0
  have hu1 : x * x ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hx1 hx1 hx0 zero_le_one
  have huLo : ((Nat.shiftRight (s * s) 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ x * x := by
    have h1 := div_le_div_of_nonneg_right (nat_shiftRight56_le (s * s)) (le_of_lt hpS)
    push_cast at h1; dsimp only [x]; have hrw : (s : ℝ) * (s : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      ((s : ℝ) / (pSNat56 : ℝ)) * ((s : ℝ) / (pSNat56 : ℝ)) := by ring
    linarith
  have huHi : x * x ≤ (natCeilShift56 (s * s) : ℝ) / (pSNat56 : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (s * s)) (le_of_lt hpS)
    push_cast at h1; dsimp only [x]; have hrw : (s : ℝ) * (s : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      ((s : ℝ) / (pSNat56 : ℝ)) * ((s : ℝ) / (pSNat56 : ℝ)) := by ring
    linarith
  have hpHi := atanPolyHi56_ge hu0 hu1 huLo huHi 4 0 (by omega)
  unfold atanHiSmall56
  have hce := div_le_div_of_nonneg_right (nat_div_le_ceilShift56 (s * atanPolyHi56 (Nat.shiftRight
    (s * s) 56) (natCeilShift56 (s * s)) 4 0)) (le_of_lt hpS)
  push_cast at hce
  have hrw : (s : ℝ) * (atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4 0 : ℝ) /
    (pSNat56 : ℝ) / (pSNat56 : ℝ) =
      x * ((atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4 0 : ℝ) / (pSNat56 :
        ℝ)) := by
    dsimp only [x]; ring
  have hmul : x * atanPolyR 9 0 (x * x) ≤
      x * ((atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4 0 : ℝ) / (pSNat56 :
        ℝ)) :=
    mul_le_mul_of_nonneg_left hpHi hx0
  exact le_trans (arctan_le_s_mul_atanPoly9 hx0) (by linarith)

private theorem pi_const_bounds :
    (qtrPiLo56 : ℝ) / (pSNat56 : ℝ) ≤ Real.pi / 4 ∧
    Real.pi / 4 ≤ (qtrPiHi56 : ℝ) / (pSNat56 : ℝ) ∧
    (halfPiLo56 : ℝ) / (pSNat56 : ℝ) ≤ Real.pi / 2 ∧
    Real.pi / 2 ≤ (halfPiHi56 : ℝ) / (pSNat56 : ℝ) := by
  have hpiL := Real.pi_gt_d20; have hpiH := Real.pi_lt_d20
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (qtrPiLo56 : ℝ) / (pSNat56 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 4 := by norm_num
    [qtrPiLo56, pSNat56]
    linarith
  · have : (3.14159265358979323847 : ℝ) / 4 ≤ (qtrPiHi56 : ℝ) / (pSNat56 : ℝ) := by norm_num
    [qtrPiHi56, pSNat56]
    linarith
  · have : (halfPiLo56 : ℝ) / (pSNat56 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 2 := by norm_num
    [halfPiLo56, pSNat56]
    linarith
  · have : (3.14159265358979323847 : ℝ) / 2 ≤ (halfPiHi56 : ℝ) / (pSNat56 : ℝ) := by norm_num
    [halfPiHi56, pSNat56]
    linarith

private theorem atanHiSmall56_le_bound {s : Nat} (hs : s ≤ pSNat56 / 2) :
    atanHiSmall56 s ≤ qtrPiLo56 := by
  have hpS := pSNat56_pos_R
  have h1 : s ≤ pSNat56 := by omega
  unfold atanHiSmall56
  have hpHi_le : atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4 0 ≤ pSNat56 :=
    by
    unfold atanPolyHi56; simp only [atanCoefHi56]; exact Nat.sub_le _ _
  have hmul : s * atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4 0 ≤ (pSNat56 /
    2) * pSNat56 :=
    Nat.mul_le_mul hs hpHi_le
  have hce : natCeilShift56 (s * atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4
    0) ≤
      natCeilShift56 ((pSNat56 / 2) * pSNat56) := by
    cases h : s * atanPolyHi56 (Nat.shiftRight (s * s) 56) (natCeilShift56 (s * s)) 4 0 with
    | zero => simp [natCeilShift56]
    | succ m =>
        rw [h] at hmul
        have hpos2 : 0 < (pSNat56 / 2) * pSNat56 := by decide
        have hk : (pSNat56 / 2) * pSNat56 = ((pSNat56 / 2) * pSNat56 - 1) + 1 := by omega
        rw [hk]; unfold natCeilShift56; dsimp only
        have hle2 : m ≤ (pSNat56 / 2) * pSNat56 - 1 := by omega
        rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow]
        exact Nat.add_le_add_right (Nat.div_le_div_right hle2) 1
  have hnum : natCeilShift56 ((pSNat56 / 2) * pSNat56) ≤ qtrPiLo56 := by decide
  exact le_trans hce hnum

theorem atanLoNonNeg56_le (q : Nat) :
    (atanLoNonNeg56 q : ℝ) / (pSNat56 : ℝ) ≤ Real.arctan ((q : ℝ) / (pSNat56 : ℝ)) := by
  have hpS := pSNat56_pos_R
  have hpSNat : 0 < pSNat56 := by decide
  have hgtNeg1 : (-1 : ℝ) < (q : ℝ) / (pSNat56 : ℝ) := by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) q) (le_of_lt hpS)]
  obtain ⟨hqL, _, hhL, _⟩ := pi_const_bounds
  unfold atanLoNonNeg56
  split
  · rename_i hcut
    exact atanLoSmall56_le (le_trans hcut (by decide))
  · split
    · rename_i hgt hle
      set tHi := natCeilDiv (Nat.shiftLeft (pSNat56 - q) 56) (pSNat56 + q)
      have htHi_le : tHi ≤ pSNat56 / 2 := by
        dsimp only [tHi, natCeilDiv]
        rw [nat_shiftLeft_eq_mul_pow, ← pSNat56_eq_pow]
        have hqgt : atanCut56 < q := Nat.lt_of_not_ge hgt
        have hhalf : pSNat56 = 2 * (pSNat56 / 2) := by norm_num [pSNat56]
        have hcut3 : 3 * atanCut56 ≥ pSNat56 := by norm_num [atanCut56, pSNat56]
        have hlt_main : (pSNat56 - q) * pSNat56 ≤ (pSNat56 + q) * (pSNat56 / 2) := by
          have h3 : 2 * (pSNat56 - q) ≤ pSNat56 + q := by omega
          calc (pSNat56 - q) * pSNat56 = (pSNat56 - q) * (2 * (pSNat56 / 2)) := by rw [← hhalf]
            _ = (2 * (pSNat56 - q)) * (pSNat56 / 2) := by ring
            _ ≤ (pSNat56 + q) * (pSNat56 / 2) := Nat.mul_le_mul_right _ h3
        have h1 : (pSNat56 - q) * pSNat56 + (pSNat56 + q) - 1 < (pSNat56 + q) * (pSNat56 / 2 + 1) :=
          by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1)
      have hsub : atanHiSmall56 tHi ≤ qtrPiLo56 := atanHiSmall56_le_bound htHi_le
      have hdenP : 0 < pSNat56 + q := by omega
      have hdenR : (0 : ℝ) < (pSNat56 : ℝ) + (q : ℝ) := by exact_mod_cast hdenP
      have hfrac : (1 - (q : ℝ) / (pSNat56 : ℝ)) / (1 + (q : ℝ) / (pSNat56 : ℝ)) ≤ (tHi : ℝ) /
        (pSNat56 : ℝ) := by
        have hc := nat_div_le_ceilDiv (Nat.shiftLeft (pSNat56 - q) 56) (pSNat56 + q) hdenP
        rw [nat_shiftLeft56_R, Nat.cast_sub hle, Nat.cast_add] at hc
        have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((pSNat56 : ℝ) - (q : ℝ)) * (pSNat56 : ℝ) / ((pSNat56 : ℝ) + (q : ℝ)) / (pSNat56
          : ℝ) =
            (1 - (q : ℝ) / (pSNat56 : ℝ)) / (1 + (q : ℝ) / (pSNat56 : ℝ)) := by
          field_simp [ne_of_gt hpS, ne_of_gt hdenR]
        linarith
      have ha := le_trans (Real.arctan_mono hfrac) (atanHiSmall56_ge (by omega : tHi ≤ pSNat56))
      have hid := arctan_eq_pi_div_four_sub hgtNeg1
      rw [Nat.cast_sub hsub, sub_div]; linarith
    · split
      · rename_i _ hgt h7
        have hlt : pSNat56 < q := Nat.lt_of_not_ge hgt
        set tLo := (Nat.shiftLeft (q - pSNat56) 56) / (q + pSNat56)
        have htLo_le : tLo ≤ pSNat56 := by
          dsimp only [tLo]; rw [nat_shiftLeft_eq_mul_pow, ← pSNat56_eq_pow]
          have hle2 : (q - pSNat56) * pSNat56 ≤ (q + pSNat56) * pSNat56 :=
            Nat.mul_le_mul_right pSNat56 (by omega)
          exact Nat.div_le_of_le_mul hle2
        have hdenP : 0 < q + pSNat56 := by omega
        have hdenR : (0 : ℝ) < (q : ℝ) + (pSNat56 : ℝ) := by exact_mod_cast hdenP
        have hfrac : (tLo : ℝ) / (pSNat56 : ℝ) ≤ ((q : ℝ) / (pSNat56 : ℝ) - 1) / ((q : ℝ) / (pSNat56
          : ℝ) + 1) := by
          have hf := nat_div_le_R (Nat.shiftLeft (q - pSNat56) 56) (q + pSNat56) hdenP
          rw [nat_shiftLeft56_R, Nat.cast_sub (le_of_lt hlt), Nat.cast_add] at hf
          have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
          have hrw : ((q : ℝ) - (pSNat56 : ℝ)) * (pSNat56 : ℝ) / ((q : ℝ) + (pSNat56 : ℝ)) /
            (pSNat56 : ℝ) =
              ((q : ℝ) / (pSNat56 : ℝ) - 1) / ((q : ℝ) / (pSNat56 : ℝ) + 1) := by
            field_simp [ne_of_gt hpS, ne_of_gt hdenR]
          linarith
        have ha := le_trans (atanLoSmall56_le htLo_le) (Real.arctan_mono hfrac)
        have hid := arctan_eq_pi_div_four_add hgtNeg1
        rw [Nat.cast_add, add_div]; linarith
      · rename_i _ hgt h7gt
        have hlt : pSNat56 < q := Nat.lt_of_not_ge hgt
        have h7lt : 16 * pSNat56 < 7 * q := Nat.lt_of_not_ge h7gt
        have hqP : 0 < q := by omega
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP
        set tHi := natCeilDiv pSSqNat56 q
        have htHi_le : tHi ≤ pSNat56 / 2 := by
          dsimp only [tHi, natCeilDiv]
          have hS2 : pSSqNat56 = pSNat56 * pSNat56 := by norm_num [pSSqNat56, pSNat56]
          have hhalf : pSNat56 = 2 * (pSNat56 / 2) := by norm_num [pSNat56]
          have h2q : 2 * pSNat56 ≤ q := by omega
          have hle_m : pSSqNat56 ≤ q * (pSNat56 / 2) := by
            calc pSSqNat56 = pSNat56 * (2 * (pSNat56 / 2)) := by rw [hS2, ← hhalf]
              _ = (2 * pSNat56) * (pSNat56 / 2) := by ring
              _ ≤ q * (pSNat56 / 2) := Nat.mul_le_mul_right _ h2q
          have h1 : pSSqNat56 + q - 1 < q * (pSNat56 / 2 + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1)
        have hsub : atanHiSmall56 tHi ≤ halfPiLo56 :=
          le_trans (atanHiSmall56_le_bound htHi_le) (by decide)
        have hinv_le : ((q : ℝ) / (pSNat56 : ℝ))⁻¹ ≤ (tHi : ℝ) / (pSNat56 : ℝ) := by
          have hc := nat_div_le_ceilDiv pSSqNat56 q hqP
          rw [pSSqNat56_R] at hc
          have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
          have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / (q : ℝ) / (pSNat56 : ℝ) = ((q : ℝ) / (pSNat56 :
            ℝ))⁻¹ := by
            field_simp [ne_of_gt hpS, ne_of_gt hqR]
          linarith
        have ha := le_trans (Real.arctan_mono hinv_le) (atanHiSmall56_ge (by omega : tHi ≤ pSNat56))
        have hid := Real.arctan_inv_of_pos (div_pos hqR hpS)
        rw [Nat.cast_sub hsub, sub_div]; linarith

theorem atanHiNonNeg56_ge (q : Nat) :
    Real.arctan ((q : ℝ) / (pSNat56 : ℝ)) ≤ (atanHiNonNeg56 q : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have hpSNat : 0 < pSNat56 := by decide
  have hgtNeg1 : (-1 : ℝ) < (q : ℝ) / (pSNat56 : ℝ) := by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) q) (le_of_lt hpS)]
  obtain ⟨_, hqH, _, hhH⟩ := pi_const_bounds
  unfold atanHiNonNeg56
  split
  · rename_i hcut
    exact atanHiSmall56_ge (le_trans hcut (by decide))
  · split
    · rename_i hgt hle
      set tLo := (Nat.shiftLeft (pSNat56 - q) 56) / (pSNat56 + q)
      have htLo_le : tLo ≤ pSNat56 / 2 := by
        dsimp only [tLo]; rw [nat_shiftLeft_eq_mul_pow, ← pSNat56_eq_pow]
        have hqgt : atanCut56 < q := Nat.lt_of_not_ge hgt
        have hhalf : pSNat56 = 2 * (pSNat56 / 2) := by norm_num [pSNat56]
        have hcut3 : 3 * atanCut56 ≥ pSNat56 := by norm_num [atanCut56, pSNat56]
        have hle_m : (pSNat56 - q) * pSNat56 ≤ (pSNat56 + q) * (pSNat56 / 2) := by
          have h3 : 2 * (pSNat56 - q) ≤ pSNat56 + q := by omega
          calc (pSNat56 - q) * pSNat56 = (pSNat56 - q) * (2 * (pSNat56 / 2)) := by rw [← hhalf]
            _ = (2 * (pSNat56 - q)) * (pSNat56 / 2) := by ring
            _ ≤ (pSNat56 + q) * (pSNat56 / 2) := Nat.mul_le_mul_right _ h3
        exact Nat.div_le_of_le_mul hle_m
      have hdenP : 0 < pSNat56 + q := by omega
      have hdenR : (0 : ℝ) < (pSNat56 : ℝ) + (q : ℝ) := by exact_mod_cast hdenP
      have hfrac : (tLo : ℝ) / (pSNat56 : ℝ) ≤ (1 - (q : ℝ) / (pSNat56 : ℝ)) / (1 + (q : ℝ) /
        (pSNat56 : ℝ)) := by
        have hf := nat_div_le_R (Nat.shiftLeft (pSNat56 - q) 56) (pSNat56 + q) hdenP
        rw [nat_shiftLeft56_R, Nat.cast_sub hle, Nat.cast_add] at hf
        have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hrw : ((pSNat56 : ℝ) - (q : ℝ)) * (pSNat56 : ℝ) / ((pSNat56 : ℝ) + (q : ℝ)) / (pSNat56
          : ℝ) =
            (1 - (q : ℝ) / (pSNat56 : ℝ)) / (1 + (q : ℝ) / (pSNat56 : ℝ)) := by
          field_simp [ne_of_gt hpS, ne_of_gt hdenR]
        linarith
      have ha := le_trans (atanLoSmall56_le (by omega : tLo ≤ pSNat56)) (Real.arctan_mono hfrac)
      have hid := arctan_eq_pi_div_four_sub hgtNeg1
      have hnsub : (qtrPiHi56 : ℝ) - (atanLoSmall56 tLo : ℝ) ≤ ((qtrPiHi56 - atanLoSmall56 tLo :
        Nat) : ℝ) := by
        by_cases h1 : atanLoSmall56 tLo ≤ qtrPiHi56
        · rw [Nat.cast_sub h1]
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h1), Nat.cast_zero]
          have : (qtrPiHi56 : ℝ) ≤ (atanLoSmall56 tLo : ℝ) := by exact_mod_cast le_of_not_ge h1
          linarith
      have hndiv := div_le_div_of_nonneg_right hnsub (le_of_lt hpS); rw [sub_div] at hndiv
      linarith
    · split
      · rename_i _ hgt h7
        have hlt : pSNat56 < q := Nat.lt_of_not_ge hgt
        set tHi := natCeilDiv (Nat.shiftLeft (q - pSNat56) 56) (q + pSNat56)
        have htHi_le : tHi ≤ pSNat56 := by
          dsimp only [tHi, natCeilDiv]; rw [nat_shiftLeft_eq_mul_pow, ← pSNat56_eq_pow]
          have hle_m : (q - pSNat56) * pSNat56 ≤ (q + pSNat56) * pSNat56 :=
            Nat.mul_le_mul_right pSNat56 (by omega)
          have h1 : (q - pSNat56) * pSNat56 + (q + pSNat56) - 1 < (q + pSNat56) * (pSNat56 + 1) :=
            by
            rw [Nat.mul_add, Nat.mul_one]; omega
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h1)
        have hdenP : 0 < q + pSNat56 := by omega
        have hdenR : (0 : ℝ) < (q : ℝ) + (pSNat56 : ℝ) := by exact_mod_cast hdenP
        have hfrac : ((q : ℝ) / (pSNat56 : ℝ) - 1) / ((q : ℝ) / (pSNat56 : ℝ) + 1) ≤ (tHi : ℝ) /
          (pSNat56 : ℝ) := by
          have hc := nat_div_le_ceilDiv (Nat.shiftLeft (q - pSNat56) 56) (q + pSNat56) hdenP
          rw [nat_shiftLeft56_R, Nat.cast_sub (le_of_lt hlt), Nat.cast_add] at hc
          have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
          have hrw : ((q : ℝ) - (pSNat56 : ℝ)) * (pSNat56 : ℝ) / ((q : ℝ) + (pSNat56 : ℝ)) /
            (pSNat56 : ℝ) =
              ((q : ℝ) / (pSNat56 : ℝ) - 1) / ((q : ℝ) / (pSNat56 : ℝ) + 1) := by
            field_simp [ne_of_gt hpS, ne_of_gt hdenR]
          linarith
        have ha := le_trans (Real.arctan_mono hfrac) (atanHiSmall56_ge htHi_le)
        have hid := arctan_eq_pi_div_four_add hgtNeg1
        rw [Nat.cast_add, add_div]; linarith
      · rename_i _ hgt h7gt
        have hlt : pSNat56 < q := Nat.lt_of_not_ge hgt
        have hqP : 0 < q := by omega
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP
        set tLo := pSSqNat56 / q
        have htLo_le : tLo ≤ pSNat56 := by
          dsimp only [tLo]
          have hS2 : pSSqNat56 = pSNat56 * pSNat56 := by norm_num [pSSqNat56, pSNat56]
          have hle2 : pSSqNat56 ≤ q * pSNat56 := by
            rw [hS2]
            exact Nat.mul_le_mul_right pSNat56 (le_of_lt hlt)
          exact Nat.div_le_of_le_mul hle2
        have hinv_ge : (tLo : ℝ) / (pSNat56 : ℝ) ≤ ((q : ℝ) / (pSNat56 : ℝ))⁻¹ := by
          have hf := nat_div_le_R pSSqNat56 q hqP
          rw [pSSqNat56_R] at hf
          have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
          have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / (q : ℝ) / (pSNat56 : ℝ) = ((q : ℝ) / (pSNat56 :
            ℝ))⁻¹ := by
            field_simp [ne_of_gt hpS, ne_of_gt hqR]
          linarith
        have ha := le_trans (atanLoSmall56_le htLo_le) (Real.arctan_mono hinv_ge)
        have hid := Real.arctan_inv_of_pos (div_pos hqR hpS)
        have hnsub : (halfPiHi56 : ℝ) - (atanLoSmall56 tLo : ℝ) ≤ ((halfPiHi56 - atanLoSmall56 tLo :
          Nat) : ℝ) := by
          by_cases h1 : atanLoSmall56 tLo ≤ halfPiHi56
          · rw [Nat.cast_sub h1]
          · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h1), Nat.cast_zero]
            have : (halfPiHi56 : ℝ) ≤ (atanLoSmall56 tLo : ℝ) := by exact_mod_cast le_of_not_ge h1
            linarith
        have hndiv := div_le_div_of_nonneg_right hnsub (le_of_lt hpS); rw [sub_div] at hndiv
        linarith

theorem siMem_atanValue56 {V : SI} {v : ℝ} (hv : siMem V v) :
    siMem (siAtanValue56 V) (Real.arctan v) := by
  cases V with
  | zero =>
      change v = 0 at hv
      rw [hv, Real.arctan_zero]
      exact siMem_zero
  | pos a b =>
      exact ⟨le_trans (atanLoNonNeg56_le a) (Real.arctan_mono hv.1),
             le_trans (Real.arctan_mono hv.2) (atanHiNonNeg56_ge b)⟩
  | neg a b =>
      unfold siAtanValue56 siMem; simp only [siMem, neg_div] at hv ⊢
      have h1 := atanHiNonNeg56_ge a
      have h2 := atanLoNonNeg56_le b
      have hm1 : Real.arctan (-((a : ℝ) / (pSNat56 : ℝ))) ≤ Real.arctan v := Real.arctan_mono hv.1
      have hm2 : Real.arctan v ≤ Real.arctan (-((b : ℝ) / (pSNat56 : ℝ))) := Real.arctan_mono hv.2
      rw [Real.arctan_neg] at hm1 hm2
      exact ⟨by linarith, by linarith⟩
  | mix a b =>
      unfold siAtanValue56 siMem; simp only [siMem, neg_div] at hv ⊢
      have h1 := atanHiNonNeg56_ge a
      have h2 := atanHiNonNeg56_ge b
      have hm1 : Real.arctan (-((a : ℝ) / (pSNat56 : ℝ))) ≤ Real.arctan v := Real.arctan_mono hv.1
      have hm2 : Real.arctan v ≤ Real.arctan ((b : ℝ) / (pSNat56 : ℝ)) := Real.arctan_mono hv.2
      rw [Real.arctan_neg] at hm1
      exact ⟨by linarith, by linarith⟩

theorem siMem_atanFirst56 {V : SI} {v : ℝ} (hv : siMem V v) :
    siMem (siAtanFirst56 V) ((1 + v ^ 2)⁻¹) := by
  have hpS := pSNat56_pos_R
  have hpS2 : (0 : ℝ) < (pSNat56 : ℝ) * (pSNat56 : ℝ) := mul_pos hpS hpS
  set R := siAbs V
  have hR_bd : |v| ≤ (R : ℝ) / (pSNat56 : ℝ) := siMem_abs hv
  have hv2_le : v ^ 2 ≤ ((R : ℝ) / (pSNat56 : ℝ)) ^ 2 := by
    have : |v| ^ 2 ≤ ((R : ℝ) / (pSNat56 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hR_bd 2
    rwa [sq_abs] at this
  set sqMin := match V with | .pos a _ => a * a | .neg _ b => b * b | _ => 0
  have hsqMin_le : (sqMin : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ v ^ 2 := by
    cases V with
    | zero | mix _ _ =>
        simp only [CharP.cast_eq_zero, zero_div]
        positivity
    | pos a _ =>
        dsimp only [sqMin]; push_cast
        have h1 : (a : ℝ) / (pSNat56 : ℝ) ≤ v := hv.1
        have h0 : 0 ≤ (a : ℝ) / (pSNat56 : ℝ) := by positivity
        have : ((a : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ h0 h1 2
        have hrw : ((a : ℝ) / (pSNat56 : ℝ)) ^ 2 = ((a : ℝ) * (a : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 :
          ℝ)) := by ring
        linarith
    | neg _ b =>
        dsimp only [sqMin]; push_cast
        have h2 : v ≤ -(b : ℝ) / (pSNat56 : ℝ) := hv.2
        have h0 : 0 ≤ (b : ℝ) / (pSNat56 : ℝ) := by positivity
        rw [neg_div] at h2
        have : ((b : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ v ^ 2 := by
          simpa only [neg_sq] using pow_le_pow_left₀ h0 (by linarith only [h2] : (b : ℝ) / (pSNat56
            : ℝ) ≤ -v) 2
        have hrw : ((b : ℝ) / (pSNat56 : ℝ)) ^ 2 = ((b : ℝ) * (b : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 :
          ℝ)) := by ring
        linarith
  have hpSSqNat : 0 < pSSqNat56 := by decide
  have hden1 : 0 < pSSqNat56 + R * R := by omega
  have hden2 : 0 < pSSqNat56 + sqMin := by omega
  unfold siAtanFirst56 siMem; dsimp only
  constructor
  · have hf := nat_div_le_R pSCubeNat56 (pSSqNat56 + R * R) hden1
    push_cast at hf; rw [pSCubeNat56_R, pSSqNat56_R] at hf
    have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
    have hdp : 0 < (pSNat56 : ℝ) * (pSNat56 : ℝ) + (R : ℝ) * (R : ℝ) := by positivity
    have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ) + (R :
      ℝ) * (R : ℝ)) / (pSNat56 : ℝ) =
        (1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2)⁻¹ := by field_simp [ne_of_gt hpS, ne_of_gt hdp]
    have hinv : (1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ := inv_anti₀ (by positivity)
      (by linarith)
    linarith
  · have hc := nat_div_le_ceilDiv pSCubeNat56 (pSSqNat56 + sqMin) hden2
    push_cast at hc; rw [pSCubeNat56_R, pSSqNat56_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hdp : 0 < (pSNat56 : ℝ) * (pSNat56 : ℝ) + (sqMin : ℝ) := by positivity
    have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ) +
      (sqMin : ℝ)) / (pSNat56 : ℝ) =
        (1 + (sqMin : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)))⁻¹ := by
      field_simp [ne_of_gt hpS, ne_of_gt hdp]
    have hinv : (1 + v ^ 2)⁻¹ ≤ (1 + (sqMin : ℝ) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    change (1 + v ^ 2)⁻¹ ≤ (natCeilDiv pSCubeNat56 (pSSqNat56 + sqMin) : ℝ) / (pSNat56 : ℝ)
    linarith

theorem siMem_capTight56 {VB : SI} {v : ℝ} (hv : siMem VB v) :
    siMem (siCapTight56 VB) ((-2 * v) / (1 + v ^ 2) ^ 2) := by
  have hpS := pSNat56_pos_R
  set u : ℝ := |v|
  have hu_nn : 0 ≤ u := abs_nonneg v
  have habs_eq : |(-2 * v) / (1 + v ^ 2) ^ 2| = (2 * u) / (1 + u ^ 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < (1 + v ^ 2) ^ 2), sq_abs]
  have hcap_bd : (2 * u) / (1 + u ^ 2) ^ 2 ≤ (cap2Nat56 : ℝ) / (pSNat56 : ℝ) := by
    have h13 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 13 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      have hs1 : 0 ≤ 13 * (u ^ 2 - 1 / 3) ^ 2 := by positivity
      have hs2 : 0 ≤ (104 / 3 : ℝ) * (u - 15 / 26) ^ 2 := by positivity
      linarith
    have hc2 : (13 / 20 : ℝ) ≤ (cap2Nat56 : ℝ) / (pSNat56 : ℝ) := by norm_num [cap2Nat56, pSNat56]
    linarith
  set R := siAbs VB
  have hR_bd : u ≤ (R : ℝ) / (pSNat56 : ℝ) := siMem_abs hv
  set r2 := match VB with
    | .pos a _ => Nat.shiftRight (a * a) 56
    | .neg _ b => Nat.shiftRight (b * b) 56
    | _ => 0
  have hr2_le : (r2 : ℝ) / (pSNat56 : ℝ) ≤ u ^ 2 := by
    rw [show u ^ 2 = v ^ 2 from sq_abs v]
    cases VB with
    | zero | mix _ _ =>
        simp only [CharP.cast_eq_zero, zero_div]
        positivity
    | pos a _ =>
        dsimp only [r2]
        have hf := div_le_div_of_nonneg_right (nat_shiftRight56_le (a * a)) (le_of_lt hpS)
        push_cast at hf
        have h0 : 0 ≤ (a : ℝ) / (pSNat56 : ℝ) := by positivity
        have hsq : ((a : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ h0 hv.1 2
        have hrw : (a : ℝ) * (a : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = ((a : ℝ) / (pSNat56 : ℝ)) ^ 2
          := by ring
        linarith
    | neg _ b =>
        dsimp only [r2]
        have hf := div_le_div_of_nonneg_right (nat_shiftRight56_le (b * b)) (le_of_lt hpS)
        push_cast at hf
        have h0 : 0 ≤ (b : ℝ) / (pSNat56 : ℝ) := by positivity
        have h2 : v ≤ -((b : ℝ) / (pSNat56 : ℝ)) := by simpa [neg_div] using hv.2
        have hsq : ((b : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ v ^ 2 := by
          simpa only [neg_sq] using pow_le_pow_left₀ h0 (by linarith only [h2] : (b : ℝ) / (pSNat56
            : ℝ) ≤ -v) 2
        have hrw : (b : ℝ) * (b : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = ((b : ℝ) / (pSNat56 : ℝ)) ^ 2
          := by ring
        linarith
  have hmain : ∀ b : Nat, (2 * u) / (1 + u ^ 2) ^ 2 ≤ (b : ℝ) / (pSNat56 : ℝ) →
      siMem (.mix b b) ((-2 * v) / (1 + v ^ 2) ^ 2) := by
    intro b hb
    obtain ⟨h1, h2⟩ := abs_le.mp (by rwa [← habs_eq] at hb)
    dsimp only [siMem]; rw [neg_div]; exact ⟨h1, h2⟩
  have hpSNat : 0 < pSNat56 := by decide
  unfold siCapTight56; dsimp only; apply hmain
  split
  · rename_i hRle1
    rw [Nat.cast_min, le_div_iff₀ hpS]
    refine le_min ?_ ((le_div_iff₀ hpS).mp hcap_bd)
    rw [← le_div_iff₀ hpS]
    set rr := Nat.shiftRight (R * R) 56
    have hrr_le : (rr : ℝ) / (pSNat56 : ℝ) ≤ ((R : ℝ) / (pSNat56 : ℝ)) ^ 2 := by
      have hf := div_le_div_of_nonneg_right (nat_shiftRight56_le (R * R)) (le_of_lt hpS)
      push_cast at hf
      have hrw : (R : ℝ) * (R : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) = ((R : ℝ) / (pSNat56 : ℝ)) ^ 2
        := by ring
      linarith
    set den := Nat.shiftRight ((pSNat56 + rr) * (pSNat56 + r2)) 56
    have hdenP : 0 < den := by
      dsimp only [den]; rw [nat_shiftRight_eq_div_pow, ← pSNat56_eq_pow]
      have h1 : pSNat56 * pSNat56 ≤ (pSNat56 + rr) * (pSNat56 + r2) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have h2 : pSNat56 ≤ (pSNat56 + rr) * (pSNat56 + r2) / pSNat56 :=
        (Nat.le_div_iff_mul_le hpSNat).mpr h1
      omega
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hdenP
    have hden_le : (den : ℝ) / (pSNat56 : ℝ) ≤ (1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) /
      (pSNat56 : ℝ)) := by
      have hf := div_le_div_of_nonneg_right (nat_shiftRight56_le ((pSNat56 + rr) * (pSNat56 + r2)))
        (le_of_lt hpS)
      push_cast at hf
      have hrw : ((pSNat56 : ℝ) + (rr : ℝ)) * ((pSNat56 : ℝ) + (r2 : ℝ)) / (pSNat56 : ℝ) / (pSNat56
        : ℝ) =
          (1 + (rr : ℝ) / (pSNat56 : ℝ)) * (1 + (r2 : ℝ) / (pSNat56 : ℝ)) := by
        field_simp [ne_of_gt hpS]
      have hr2_nn : (0 : ℝ) ≤ (r2 : ℝ) / (pSNat56 : ℝ) := by positivity
      linarith only [hf, hrw, mul_le_mul_of_nonneg_right (by linarith only [hrr_le] : 1 + (rr : ℝ) /
        (pSNat56 : ℝ) ≤ 1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2) (by linarith only [hr2_nn] : 0 ≤ 1 + (r2
        : ℝ) / (pSNat56 : ℝ))]
    have hRle1R : (R : ℝ) / (pSNat56 : ℝ) ≤ 1 := (div_le_one hpS).mpr (by exact_mod_cast hRle1)
    have hmono : (2 * u) / (1 + u ^ 2) ≤ (2 * ((R : ℝ) / (pSNat56 : ℝ))) / (1 + ((R : ℝ) / (pSNat56
      : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ (R : ℝ) / (pSNat56 : ℝ) - u := by linarith only [hR_bd]
      have h2 : 0 ≤ 1 - u * ((R : ℝ) / (pSNat56 : ℝ)) := by
        have hmul1 : u * ((R : ℝ) / (pSNat56 : ℝ)) ≤ 1 * 1 :=
          mul_le_mul (le_trans hR_bd hRle1R) hRle1R (by positivity) zero_le_one
        linarith only [hmul1]
      have hid : 2 * ((R : ℝ) / (pSNat56 : ℝ)) * (1 + u ^ 2) - 2 * u * (1 + ((R : ℝ) / (pSNat56 :
        ℝ)) ^ 2) =
          2 * ((R : ℝ) / (pSNat56 : ℝ) - u) * (1 - u * ((R : ℝ) / (pSNat56 : ℝ))) := by ring
      linarith only [hid, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2]
    have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤
        (2 * ((R : ℝ) / (pSNat56 : ℝ))) / ((1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) /
          (pSNat56 : ℝ))) := by
      have h1 : (2 * u) / (1 + u ^ 2) ^ 2 = ((2 * u) / (1 + u ^ 2)) / (1 + u ^ 2) := by rw [div_div,
        sq]
      have h2 : ((2 * u) / (1 + u ^ 2)) / (1 + u ^ 2) ≤
          ((2 * ((R : ℝ) / (pSNat56 : ℝ))) / (1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2)) / (1 + (r2 : ℝ) /
            (pSNat56 : ℝ)) :=
        div_le_div₀ (by positivity) hmono (by positivity) (by linarith)
      rw [h1]; exact le_trans h2 (by rw [div_div])
    have hstep2 : (2 * ((R : ℝ) / (pSNat56 : ℝ))) / ((1 + ((R : ℝ) / (pSNat56 : ℝ)) ^ 2) * (1 + (r2
      : ℝ) / (pSNat56 : ℝ))) ≤
        (2 * ((R : ℝ) / (pSNat56 : ℝ))) / ((den : ℝ) / (pSNat56 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hdenR hpS) hden_le
    have hc := nat_div_le_ceilDiv (Nat.shiftLeft (2 * R) 56) den hdenP
    rw [nat_shiftLeft56_R] at hc; push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : 2 * (R : ℝ) * (pSNat56 : ℝ) / (den : ℝ) / (pSNat56 : ℝ) =
        (2 * ((R : ℝ) / (pSNat56 : ℝ))) / ((den : ℝ) / (pSNat56 : ℝ)) := by
      field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    change (2 * u) / (1 + u ^ 2) ^ 2 ≤ (natCeilDiv (Nat.shiftLeft (2 * R) 56) den : ℝ) / (pSNat56 :
      ℝ)
    linarith
  · rw [Nat.cast_min, le_div_iff₀ hpS]
    refine le_min ?_ ((le_div_iff₀ hpS).mp hcap_bd)
    rw [← le_div_iff₀ hpS]
    have hdenP : 0 < pSNat56 + r2 := by omega
    have hdenR : (0 : ℝ) < (pSNat56 : ℝ) + (r2 : ℝ) := by exact_mod_cast hdenP
    have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + (r2 : ℝ) / (pSNat56 : ℝ)) := by
      have h2u : 2 * u ≤ 1 + u ^ 2 := by linarith only [sq_nonneg (u - 1)]
      have h1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + u ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp := mul_le_mul_of_nonneg_right h2u (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)
        have hsq : (1 + u ^ 2) ^ 2 = (1 + u ^ 2) * (1 + u ^ 2) := sq _
        linarith only [hp, hsq]
      have h2 : 1 / (1 + u ^ 2) ≤ 1 / (1 + (r2 : ℝ) / (pSNat56 : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hc := nat_div_le_ceilDiv pSSqNat56 (pSNat56 + r2) hdenP
    push_cast at hc; rw [pSSqNat56_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : (pSNat56 : ℝ) * (pSNat56 : ℝ) / ((pSNat56 : ℝ) + (r2 : ℝ)) / (pSNat56 : ℝ) =
        1 / (1 + (r2 : ℝ) / (pSNat56 : ℝ)) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    change (2 * u) / (1 + u ^ 2) ^ 2 ≤ (natCeilDiv pSSqNat56 (pSNat56 + r2) : ℝ) / (pSNat56 : ℝ)
    linarith

/-! ## 4. `Tree4.get_setAux` Soundness -/

private theorem nat_land_3_eq (n : Nat) : Nat.land n 3 = n % 4 := by
  have h : (3 : Nat) = 2 ^ 2 - 1 := rfl
  rw [show Nat.land n 3 = n &&& (2 ^ 2 - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_shiftRight_2_eq (n : Nat) : Nat.shiftRight n 2 = n / 4 := by
  rw [nat_shiftRight_eq_div_pow]; rfl

private theorem tree4_get_node_succ {α : Type} (v : Option α) (c0 c1 c2 c3 : Tree4 α) (k : Nat) :
    (Tree4.node v c0 c1 c2 c3).get (k + 1) =
      match Nat.land (k + 1) 3 with
      | 0 => c0.get (Nat.shiftRight (k + 1) 2)
      | 1 => c1.get (Nat.shiftRight (k + 1) 2)
      | 2 => c2.get (Nat.shiftRight (k + 1) 2)
      | _ => c3.get (Nat.shiftRight (k + 1) 2) := rfl

private theorem tree4_setAux_empty_succ {α : Type} (fuel i' : Nat) (x : α) :
    Tree4.empty.setAux (fuel + 1) (i' + 1) x =
      match Nat.land (i' + 1) 3 with
      | 0 => .node none (Tree4.empty.setAux fuel (Nat.shiftRight (i' + 1) 2) x) .empty .empty .empty
      | 1 => .node none .empty (Tree4.empty.setAux fuel (Nat.shiftRight (i' + 1) 2) x) .empty .empty
      | 2 => .node none .empty .empty (Tree4.empty.setAux fuel (Nat.shiftRight (i' + 1) 2) x) .empty
      | _ => .node none .empty .empty .empty (Tree4.empty.setAux fuel (Nat.shiftRight (i' + 1) 2) x)
        := rfl

private theorem tree4_setAux_node_succ {α : Type} (fuel i' : Nat) (v : Option α) (c0 c1 c2 c3 :
  Tree4 α) (x : α) :
    (Tree4.node v c0 c1 c2 c3).setAux (fuel + 1) (i' + 1) x =
      match Nat.land (i' + 1) 3 with
      | 0 => .node v (c0.setAux fuel (Nat.shiftRight (i' + 1) 2) x) c1 c2 c3
      | 1 => .node v c0 (c1.setAux fuel (Nat.shiftRight (i' + 1) 2) x) c2 c3
      | 2 => .node v c0 c1 (c2.setAux fuel (Nat.shiftRight (i' + 1) 2) x) c3
      | _ => .node v c0 c1 c2 (c3.setAux fuel (Nat.shiftRight (i' + 1) 2) x) := rfl

private theorem ite_congr_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b :
  α) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · simp only [hp, h.mp hp, ↓reduceIte]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    simp only [hp, hq, ↓reduceIte]

theorem Tree4.get_setAux {α : Type} :
    ∀ (fuel : Nat) (t : Tree4 α) (i j : Nat) (x : α),
      i < 4 ^ fuel →
      (t.setAux (fuel + 1) i x).get j = if j = i then some x else t.get j
  | 0, t, i, j, x, hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      cases t with
      | empty =>
          cases j with
          | zero => rfl
          | succ j' =>
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              change (Tree4.node (some x) .empty .empty .empty .empty).get (j' + 1) = none
              rw [tree4_get_node_succ]
              match Nat.land (j' + 1) 3 with
              | 0 | 1 | 2 | _ + 3 => rfl
      | node val c0 c1 c2 c3 =>
          cases j with
          | zero => rfl
          | succ j' => simp only [Nat.succ_ne_zero, ↓reduceIte]; rfl
  | fuel + 1, t, i, j, x, hi => by
      have hi_div : i / 4 < 4 ^ fuel := by
        rw [Nat.pow_succ] at hi; exact Nat.div_lt_of_lt_mul (by omega)
      cases t with
      | empty =>
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j' =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte]
                  change (Tree4.node (some x) .empty .empty .empty .empty).get (j' + 1) = none
                  rw [tree4_get_node_succ]
                  match Nat.land (j' + 1) 3 with
                  | 0 | 1 | 2 | _ + 3 => rfl
          | succ i' =>
              have hq : Nat.shiftRight (i' + 1) 2 < 4 ^ fuel := by rw [nat_shiftRight_2_eq]; exact
                hi_div
              have hmod : Nat.land (i' + 1) 3 < 4 := by rw [nat_land_3_eq]; exact Nat.mod_lt _ (by
                decide)
              cases j with
              | zero =>
                  simp only [Nat.zero_ne_add_one, ↓reduceIte, tree4_setAux_empty_succ]
                  match Nat.land (i' + 1) 3 with
                  | 0 | 1 | 2 | _ + 3 => rfl
              | succ j' =>
                  have hm_j : Nat.land (j' + 1) 3 < 4 := by
                    rw [nat_land_3_eq]
                    exact Nat.mod_lt _ (by decide)
                  have ih := Tree4.get_setAux fuel .empty (Nat.shiftRight (i' + 1) 2)
                    (Nat.shiftRight (j' + 1) 2) x hq
                  rw [tree4_setAux_empty_succ]
                  generalize hri : Nat.land (i' + 1) 3 = ri at hmod ⊢
                  have hri_mod : (i' + 1) % 4 = ri := by rw [← nat_land_3_eq]; exact hri
                  have hiff : ri = Nat.land (j' + 1) 3 →
                      (Nat.shiftRight (j' + 1) 2 = Nat.shiftRight (i' + 1) 2 ↔ j' + 1 = i' + 1) :=
                        by
                    intro heq; rw [nat_land_3_eq] at heq; rw [nat_shiftRight_2_eq,
                      nat_shiftRight_2_eq]; omega
                  have hne : ri ≠ Nat.land (j' + 1) 3 → j' + 1 ≠ i' + 1 := by
                    intro hneq heq; rw [heq, hri] at hneq; exact hneq rfl
                  rcases (show ri = 0 ∨ ri = 1 ∨ ri = 2 ∨ ri = 3 by omega) with rfl | rfl | rfl |
                    rfl <;>
                  · simp only; rw [tree4_get_node_succ]
                    generalize hrj : Nat.land (j' + 1) 3 = rj at hm_j ⊢
                    rcases (show rj = 0 ∨ rj = 1 ∨ rj = 2 ∨ rj = 3 by omega) with rfl | rfl | rfl |
                      rfl <;>
                    ( simp only
                      first
                      | (rw [ih]; exact ite_congr_iff (hiff hrj.symm) _ _)
                      | (simp only [hne (by rw [hrj]; omega), ↓reduceIte]; rfl) )
      | node val c0 c1 c2 c3 =>
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j' => simp only [Nat.succ_ne_zero, ↓reduceIte]; rfl
          | succ i' =>
              have hq : Nat.shiftRight (i' + 1) 2 < 4 ^ fuel := by rw [nat_shiftRight_2_eq]; exact
                hi_div
              have hmod : Nat.land (i' + 1) 3 < 4 := by rw [nat_land_3_eq]; exact Nat.mod_lt _ (by
                decide)
              cases j with
              | zero =>
                  simp only [Nat.zero_ne_add_one, ↓reduceIte, tree4_setAux_node_succ]
                  match Nat.land (i' + 1) 3 with
                  | 0 | 1 | 2 | _ + 3 => rfl
              | succ j' =>
                  have hm_j : Nat.land (j' + 1) 3 < 4 := by
                    rw [nat_land_3_eq]
                    exact Nat.mod_lt _ (by decide)
                  have ih0 := Tree4.get_setAux fuel c0 (Nat.shiftRight (i' + 1) 2) (Nat.shiftRight
                    (j' + 1) 2) x hq
                  have ih1 := Tree4.get_setAux fuel c1 (Nat.shiftRight (i' + 1) 2) (Nat.shiftRight
                    (j' + 1) 2) x hq
                  have ih2 := Tree4.get_setAux fuel c2 (Nat.shiftRight (i' + 1) 2) (Nat.shiftRight
                    (j' + 1) 2) x hq
                  have ih3 := Tree4.get_setAux fuel c3 (Nat.shiftRight (i' + 1) 2) (Nat.shiftRight
                    (j' + 1) 2) x hq
                  rw [tree4_setAux_node_succ]
                  generalize hri : Nat.land (i' + 1) 3 = ri at hmod ⊢
                  have hri_mod : (i' + 1) % 4 = ri := by rw [← nat_land_3_eq]; exact hri
                  have hiff : ri = Nat.land (j' + 1) 3 →
                      (Nat.shiftRight (j' + 1) 2 = Nat.shiftRight (i' + 1) 2 ↔ j' + 1 = i' + 1) :=
                        by
                    intro heq; rw [nat_land_3_eq] at heq; rw [nat_shiftRight_2_eq,
                      nat_shiftRight_2_eq]; omega
                  have hne : ri ≠ Nat.land (j' + 1) 3 → j' + 1 ≠ i' + 1 := by
                    intro hneq heq; rw [heq, hri] at hneq; exact hneq rfl
                  rcases (show ri = 0 ∨ ri = 1 ∨ ri = 2 ∨ ri = 3 by omega) with rfl | rfl | rfl |
                    rfl <;>
                  · simp only; rw [tree4_get_node_succ, tree4_get_node_succ]
                    generalize hrj : Nat.land (j' + 1) 3 = rj at hm_j ⊢
                    rcases (show rj = 0 ∨ rj = 1 ∨ rj = 2 ∨ rj = 3 by omega) with rfl | rfl | rfl |
                      rfl <;>
                    ( simp only
                      first
                      | (rw [ih0]; exact ite_congr_iff (hiff hrj.symm) _ _)
                      | (rw [ih1]; exact ite_congr_iff (hiff hrj.symm) _ _)
                      | (rw [ih2]; exact ite_congr_iff (hiff hrj.symm) _ _)
                      | (rw [ih3]; exact ite_congr_iff (hiff hrj.symm) _ _)
                      | simp only [hne (by rw [hrj]; omega), ↓reduceIte] )


end Kepler.Nli.Engines.LpCompact.V2Sound
