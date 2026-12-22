/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingConcavSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSound

/-!
# Wing AA1Sound

Kepler.Nli.OxCompact.Masters.WingAA1Sound — Complete Soundness Bridge for Pure-`Nat` `WingAA1Core`.

Proves `oxD2Wing_pos_of_aa1` (exact drop-in replacement for `FlatJet56.oxD2Wing_pos_of_flat56`!),
reusing `WingConcavSound.oxD2WingTarget` and `OxCompact.{mm1_bounds_real, mm2_bounds_real,
pi_bounds_real}`.

Pure elementary real algebra (`abs_le`, `nlinarith`, `ring`, `field_simp`):
ZERO `HasDerivAt`, ZERO `MVT`, ZERO `SJet56`, ZERO `Tree8`, ZERO `FoldI`, ZERO `sorry`!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact


/-! ## 1. Scale Constants & Pure-`Nat` `AASN` Real Interpretation -/

theorem aaPS56_R : (aaPS56 : ℝ) = 72057594037927936 := by norm_num [aaPS56]
theorem aaPS56_pos_R : (0 : ℝ) < (aaPS56 : ℝ) := by norm_num [aaPS56]
theorem aaPS56_ne_R : (aaPS56 : ℝ) ≠ 0 := ne_of_gt aaPS56_pos_R
private theorem aaPSSq56_R : (aaPSSq56 : ℝ) = (aaPS56 : ℝ) * (aaPS56 : ℝ) := by
  norm_num [aaPSSq56, aaPS56]
private theorem aaFourPSSq56_R : (aaFourPSSq56 : ℝ) = 4 * ((aaPS56 : ℝ) * (aaPS56 : ℝ)) := by
  norm_num [aaFourPSSq56, aaPS56]
private theorem aaFourPCube56_R :
    (aaFourPCube56 : ℝ) = 4 * ((aaPS56 : ℝ) * (aaPS56 : ℝ) * (aaPS56 : ℝ)) := by
  norm_num [aaFourPCube56, aaPS56]

private theorem natAdd_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem natMul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private theorem nat_shiftRight_eq_div_pow (n k : Nat) : Nat.shiftRight n k = n / 2 ^ k := by
  simp [Nat.shiftRight_eq_div_pow]

private theorem nat_shiftLeft_56_R (n : Nat) :
    (Nat.shiftLeft n 56 : ℝ) = (n : ℝ) * (aaPS56 : ℝ) := by
  rw [show Nat.shiftLeft n 56 = n * 2 ^ 56 from Nat.shiftLeft_eq n 56]; push_cast; norm_num [aaPS56]

private theorem nat_shiftLeft_2_R (n : Nat) : (Nat.shiftLeft n 2 : ℝ) = 4 * (n : ℝ) := by
  rw [show Nat.shiftLeft n 2 = n * 2 ^ 2 from Nat.shiftLeft_eq n 2]; push_cast; ring

/-- Real value of sign-magnitude `AASN`. -/
def aaSVal : AASN → ℝ
  | .pos n => (n : ℝ)
  | .neg n => -(n : ℝ)

@[simp] private theorem aaSVal_pos (n : Nat) : aaSVal (.pos n) = (n : ℝ) := rfl
@[simp] private theorem aaSVal_neg (n : Nat) : aaSVal (.neg n) = -(n : ℝ) := rfl
@[simp] private theorem aaSVal_zero : aaSVal aaZeroS = 0 := by simp [aaZeroS]

private theorem aaAbs_R (x : AASN) : (aaAbs x : ℝ) = |aaSVal x| := by
  cases x with
  | pos m => simp only [aaAbs, aaSVal_pos]; exact (abs_of_nonneg (Nat.cast_nonneg m)).symm
  | neg m => simp only [aaAbs, aaSVal_neg, abs_neg]; exact (abs_of_nonneg (Nat.cast_nonneg m)).symm

private theorem aaSVal_sNeg (x : AASN) : aaSVal (aaSNeg x) = -aaSVal x := by
  cases x <;> simp [aaSNeg]

theorem aaSVal_sAdd (x y : AASN) : aaSVal (aaSAdd x y) = aaSVal x + aaSVal y := by
  cases x with
  | pos a =>
    cases y with
    | pos b => simp [aaSAdd]
    | neg b =>
      dsimp only [aaSAdd]
      cases h : Nat.ble b a
      · have hlt : a < b := Nat.lt_of_not_ge (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
        simp [Nat.cast_sub hlt.le]; ring
      · have hle : b ≤ a := Nat.ble_eq.mp h
        simp [Nat.cast_sub hle]; ring
  | neg a =>
    cases y with
    | pos b =>
      dsimp only [aaSAdd]
      cases h : Nat.ble a b
      · have hlt : b < a := Nat.lt_of_not_ge (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
        simp [Nat.cast_sub hlt.le]; ring
      · have hle : a ≤ b := Nat.ble_eq.mp h
        simp [Nat.cast_sub hle]; ring
    | neg b => simp [aaSAdd]; ring

private theorem aaSVal_sSub (x y : AASN) : aaSVal (aaSSub x y) = aaSVal x - aaSVal y := by
  cases x with
  | pos a =>
    cases y with
    | pos b =>
      dsimp only [aaSSub]
      cases h : Nat.ble b a
      · have hlt : a < b := Nat.lt_of_not_ge (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
        simp [Nat.cast_sub hlt.le]
      · have hle : b ≤ a := Nat.ble_eq.mp h
        simp [Nat.cast_sub hle]
    | neg b => simp [aaSSub]
  | neg a =>
    cases y with
    | pos b => simp [aaSSub]; ring
    | neg b =>
      dsimp only [aaSSub]
      cases h : Nat.ble a b
      · have hlt : b < a := Nat.lt_of_not_ge (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
        simp [Nat.cast_sub hlt.le]; ring
      · have hle : a ≤ b := Nat.ble_eq.mp h
        simp [Nat.cast_sub hle]; ring

private theorem aaSVal_sMul (x y : AASN) : aaSVal (aaSMul x y) = aaSVal x * aaSVal y := by
  cases x <;> cases y <;> simp [aaSMul]

private theorem aaSVal_sAdd2 (x : AASN) : aaSVal (aaSAdd2 x) = 2 * aaSVal x := by
  cases x <;> simp [aaSAdd2] <;> ring

private theorem aaSVal_sAdd3 (x : AASN) : aaSVal (aaSAdd3 x) = 3 * aaSVal x := by
  cases x <;> simp [aaSAdd3] <;> ring

private theorem aaSVal_sAdd4 (x : AASN) : aaSVal (aaSAdd4 x) = 4 * aaSVal x := by
  cases x <;> simp [aaSAdd4, Nat.shiftLeft_eq] <;> ring

private theorem aaSVal_sNeg4 (x : AASN) : aaSVal (aaSNeg4 x) = -4 * aaSVal x := by
  cases x <;> simp [aaSNeg4, Nat.shiftLeft_eq] <;> ring

private theorem nat_trunc_div_err (m D : Nat) (hD : 0 < D) :
    0 ≤ (m : ℝ) / (D : ℝ) - ((m / D : Nat) : ℝ) ∧
    (m : ℝ) / (D : ℝ) - ((m / D : Nat) : ℝ) ≤ 1 := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlo : ((m / D : Nat) : ℝ) * (D : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_mul_le_self m D
  have hhi : (m : ℝ) ≤ (((m / D : Nat) : ℝ) + 1) * (D : ℝ) := by
    have := Nat.lt_div_mul_add (a := m) (b := D) hD
    exact_mod_cast (le_of_lt (show m < (m / D + 1) * D by linarith))
  exact ⟨by linarith [(le_div_iff₀ hDR).mpr hlo], by linarith [(div_le_iff₀ hDR).mpr hhi]⟩

theorem aaTrunc56_err (x : AASN) :
    |aaSVal x / (aaPS56 : ℝ) - aaSVal (aaTrunc56 x)| ≤ 1 := by
  have h2p : 2 ^ 56 = aaPS56 := by norm_num [aaPS56]
  have hP : 0 < aaPS56 := by norm_num [aaPS56]
  cases x with
  | pos m =>
    simp only [aaTrunc56, aaSVal_pos, nat_shiftRight_eq_div_pow, h2p]
    obtain ⟨h1, h2⟩ := nat_trunc_div_err m aaPS56 hP
    rw [abs_le]; constructor <;> linarith
  | neg m =>
    simp only [aaTrunc56, aaSVal_neg, nat_shiftRight_eq_div_pow, h2p]
    obtain ⟨h1, h2⟩ := nat_trunc_div_err m aaPS56 hP
    rw [show -(m : ℝ) / (aaPS56 : ℝ) - -((m / aaPS56 : Nat) : ℝ) =
        -((m : ℝ) / (aaPS56 : ℝ) - ((m / aaPS56 : Nat) : ℝ)) by ring, abs_neg, abs_le]
    constructor <;> linarith

private theorem aaMulTrunc56_eq (x y : AASN) :
    aaMulTrunc56 x y = aaTrunc56 (aaSMul x y) := by
  cases x <;> cases y <;> rfl

private theorem aaMulTrunc56_err (x y : AASN) :
    |(aaSVal x * aaSVal y) / (aaPS56 : ℝ) - aaSVal (aaMulTrunc56 x y)| ≤ 1 := by
  rw [aaMulTrunc56_eq, ← aaSVal_sMul]; exact aaTrunc56_err (aaSMul x y)

private theorem aaMulNegNatTrunc56_eq (k : Nat) (x : AASN) :
    aaMulNegNatTrunc56 k x = aaTrunc56 (aaSMul (.neg k) x) := by
  cases x <;> rfl

private theorem aaMulNegNatTrunc56_err (k : Nat) (x : AASN) :
    |(-(k : ℝ) * aaSVal x) / (aaPS56 : ℝ) - aaSVal (aaMulNegNatTrunc56 k x)| ≤ 1 := by
  rw [aaMulNegNatTrunc56_eq, ← aaSVal_neg k, ← aaSVal_sMul]; exact aaTrunc56_err _

private theorem aaMulAddTrunc56_err (xc yk yc xk : AASN) :
    |(aaSVal xc * aaSVal yk + aaSVal yc * aaSVal xk) / (aaPS56 : ℝ) -
      aaSVal (aaMulAddTrunc56 xc yk yc xk)| ≤ 1 := by
  unfold aaMulAddTrunc56
  rw [← aaSVal_sMul xc yk, ← aaSVal_sMul yc xk, ← aaSVal_sAdd]
  exact aaTrunc56_err _

private theorem aaMul2Trunc56_eq (c ak : AASN) :
    aaMul2Trunc56 c ak = aaTrunc56 (aaSMul (aaSAdd2 c) ak) := by
  cases c <;> cases ak <;> rfl

private theorem aaMul2Trunc56_err (c ak : AASN) :
    |(2 * aaSVal c * aaSVal ak) / (aaPS56 : ℝ) - aaSVal (aaMul2Trunc56 c ak)| ≤ 1 := by
  rw [aaMul2Trunc56_eq, ← aaSVal_sAdd2 c, ← aaSVal_sMul]; exact aaTrunc56_err _

theorem aaCeilShift56_ge (n : Nat) :
    (n : ℝ) / (aaPS56 : ℝ) ≤ (aaCeilShift56 n : ℝ) := by
  have hP : (0 : ℝ) < (aaPS56 : ℝ) := aaPS56_pos_R
  unfold aaCeilShift56
  cases h : Nat.beq n 0
  · simp only [nat_shiftRight_eq_div_pow, show 2 ^ 56 = aaPS56 by norm_num [aaPS56],
      natAdd_eq, Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_add, Nat.cast_one]
    have hhi : n < (n / aaPS56 + 1) * aaPS56 := by
      have := Nat.lt_div_mul_add (a := n) (b := aaPS56) (by norm_num [aaPS56]); linarith
    have hhiR : (n : ℝ) ≤ (((n / aaPS56 : Nat) : ℝ) + 1) * (aaPS56 : ℝ) := by
      exact_mod_cast le_of_lt hhi
    exact (div_le_iff₀ hP).mpr hhiR
  · have hn0 : n = 0 := Nat.eq_of_beq_eq_true h
    subst hn0; simp

theorem aaCeilDiv_ge (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (aaCeilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  unfold aaCeilDiv
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.lt_div_mul_add (a := a + b - 1) (b := b) hb
    have h2 : (a + b - 1) / b * b + b = ((a + b - 1) / b + 1) * b := by ring
    omega
  change (a : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) * (b : ℝ)
  exact_mod_cast hnat

private theorem nat_div_le_R (a b : Nat) (hb : 0 < b) :
    ((Nat.div a b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

theorem aaSubPosOpt_spec {c : AASN} {r l : Nat} (h : aaSubPosOpt c r = some l) :
    0 < l ∧ aaSVal c = ((l + r : Nat) : ℝ) := by
  cases c with
  | neg _ => simp [aaSubPosOpt] at h
  | pos m =>
    unfold aaSubPosOpt at h; dsimp only at h
    cases hble : Nat.ble (Nat.succ r) m with
    | false => rw [hble] at h; cases h
    | true =>
      rw [hble] at h; injection h with hl; subst hl
      have hle : r + 1 ≤ m := by simpa [Nat.succ_eq_add_one] using Nat.ble_eq.mp hble
      exact ⟨Nat.sub_pos_of_lt (Nat.lt_of_succ_le hle),
        by simp only [aaSVal_pos]; exact_mod_cast (Nat.sub_add_cancel (Nat.le_of_succ_le hle)).symm⟩

/-! ## 2. Affine Enclosure Semantics `aaMem` -/

/-- Affine form and remainder bound containing a real value at the normalized coordinates. -/
def aaMem (u : Fin 6 → ℝ) (X : AA6) (v : ℝ) : Prop :=
  match X with
  | .const c e => |v * (aaPS56 : ℝ) - aaSVal c| ≤ (e : ℝ)
  | .aff c a0 a1 a2 a3 a4 a5 e =>
      |v * (aaPS56 : ℝ) -
        (aaSVal c + aaSVal a0 * u 0 + aaSVal a1 * u 1 + aaSVal a2 * u 2 +
          aaSVal a3 * u 3 + aaSVal a4 * u 4 + aaSVal a5 * u 5)| ≤ (e : ℝ)

@[simp] private theorem aaMem_const_iff (u : Fin 6 → ℝ) (c : AASN) (e : Nat) (v : ℝ) :
    aaMem u (.const c e) v ↔ |v * (aaPS56 : ℝ) - aaSVal c| ≤ (e : ℝ) := Iff.rfl

@[simp] private theorem aaMem_aff_iff (u : Fin 6 → ℝ) (c a0 a1 a2 a3 a4 a5 : AASN) (e : Nat) (v : ℝ)
  :
    aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v ↔
      |v * (aaPS56 : ℝ) -
        (aaSVal c + aaSVal a0 * u 0 + aaSVal a1 * u 1 + aaSVal a2 * u 2 +
          aaSVal a3 * u 3 + aaSVal a4 * u 4 + aaSVal a5 * u 5)| ≤ (e : ℝ) := Iff.rfl

/-- Evaluate the linear part of a six-coordinate affine form. -/
def aaLin (u : Fin 6 → ℝ) (a0 a1 a2 a3 a4 a5 : AASN) : ℝ :=
  aaSVal a0 * u 0 + aaSVal a1 * u 1 + aaSVal a2 * u 2 +
  aaSVal a3 * u 3 + aaSVal a4 * u 4 + aaSVal a5 * u 5

/-- Sum of the absolute values of the six scaled integer affine coefficients. -/
def aaLinAbs (a0 a1 a2 a3 a4 a5 : AASN) : Nat :=
  Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
    (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5)))

private theorem aaLin_abs_le {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    (a0 a1 a2 a3 a4 a5 : AASN) :
    |aaLin u a0 a1 a2 a3 a4 a5| ≤ (aaLinAbs a0 a1 a2 a3 a4 a5 : ℝ) := by
  have hb : ∀ (a : AASN) (i : Fin 6), |aaSVal a * u i| ≤ (aaAbs a : ℝ) := fun a i => by
    rw [abs_mul, aaAbs_R]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu i)
  unfold aaLin aaLinAbs
  simp only [natAdd_eq, Nat.cast_add]
  have h0 := hb a0 0; have h1 := hb a1 1; have h2 := hb a2 2
  have h3 := hb a3 3; have h4 := hb a4 4; have h5 := hb a5 5
  rw [abs_le] at h0 h1 h2 h3 h4 h5 ⊢
  constructor <;> linarith

theorem aaMem_interval {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {c a0 a1 a2 a3 a4 a5 : AASN} {e : Nat} {v : ℝ}
    (hv : aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v) :
    aaSVal c - ((Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5) : Nat) : ℝ) ≤ v * (aaPS56 : ℝ) ∧
    v * (aaPS56 : ℝ) ≤ aaSVal c + ((Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5) : Nat) : ℝ) := by
  have hl := aaLin_abs_le hu a0 a1 a2 a3 a4 a5
  rw [aaMem_aff_iff] at hv
  have hv' : |v * (aaPS56 : ℝ) - (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5)| ≤ (e : ℝ) := by
    dsimp only [aaLin]; convert hv using 2; ring
  rw [abs_le] at hv' hl
  simp only [natAdd_eq, Nat.cast_add]; constructor <;> linarith

theorem aaPosB_pos {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X : AA6} {v : ℝ} (hv : aaMem u X v) (hpos : aaPosB X = true) : 0 < v := by
  have hP : (0 : ℝ) < (aaPS56 : ℝ) := aaPS56_pos_R
  cases X with
  | const c e =>
    cases c with
    | neg _ => simp [aaPosB] at hpos
    | pos m =>
      have hle : e + 1 ≤ m := Nat.ble_eq.mp hpos
      have hmR : (e : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle
      rw [aaMem_const_iff, aaSVal_pos, abs_le] at hv
      exact (mul_pos_iff_of_pos_right hP).mp (by linarith)
  | aff c a0 a1 a2 a3 a4 a5 e =>
    cases c with
    | neg _ => simp [aaPosB] at hpos
    | pos m =>
      have hle : Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5) + 1 ≤ m := Nat.ble_eq.mp hpos
      have hmR : ((Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5) : Nat) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast hle
      have hlo := (aaMem_interval hu hv).1
      rw [aaSVal_pos] at hlo
      exact (mul_pos_iff_of_pos_right hP).mp (by linarith)

/-! ## 3. Constants & Input Box Soundness -/

private theorem aaMem_const_of_bounds {u : Fin 6 → ℝ} {c : AASN} {e : Nat} {v : ℝ}
    (h1 : aaSVal c - (e : ℝ) ≤ v * (aaPS56 : ℝ))
    (h2 : v * (aaPS56 : ℝ) ≤ aaSVal c + (e : ℝ)) :
    aaMem u (.const c e) v := by
  rw [aaMem_const_iff, abs_le]; constructor <;> linarith

private theorem div_le_div_bound {a a' b b' : ℝ}
    (ha : 0 ≤ a') (hb : 0 < b) (hb' : 0 < b')
    (ha_le : a ≤ a') (hb_le : b' ≤ b) : a / b ≤ a' / b' := by
  rw [div_le_div_iff₀ hb hb']
  exact le_trans (mul_le_mul_of_nonneg_right ha_le hb'.le) (mul_le_mul_of_nonneg_left hb_le ha)

theorem aaMem_4Mm1Pi (u : Fin 6 → ℝ) : aaMem u aa4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  apply aaMem_const_of_bounds
  · rw [aaSVal_pos, aaPS56_R]
    have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤
      4 * mm1 / Real.pi :=
      div_le_div_bound (by linarith) (by norm_num) hpi (by linarith) hp2
    have : 92854953177363685 / 72057594037927936 ≤ 4 * mm1 / Real.pi := le_trans (by norm_num) h4a
    linarith [show (92854955965992574 : ℝ) - 2788628890 = 92854953177363684 by norm_num]
  · rw [aaSVal_pos, aaPS56_R]
    have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 /
      50000000000000000000) :=
      div_le_div_bound (by norm_num) hpi (by norm_num) (by linarith) hp1
    have : 4 * mm1 / Real.pi ≤ 92854958754621464 / 72057594037927936 := le_trans h4b (by norm_num)
    linarith [show (92854955965992574 : ℝ) + 2788628890 = 92854958754621464 by norm_num]

theorem aaMem_Gchi0 (u : Fin 6 → ℝ) : aaMem u aaGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4
    * mm1 / Real.pi :=
    div_le_div_bound (by linarith) (by norm_num) hpi (by linarith) hp2
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) :=
    div_le_div_bound (by norm_num) hpi (by norm_num) (by linarith) hp1
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2
    / Real.pi :=
    div_le_div_bound (by linarith) (by norm_num) hpi hm2a hp2
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) :=
    div_le_div_bound (by norm_num) hpi (by norm_num) hm2b hp1
  unfold gchi0R aaGchi0
  exact aaMem_const_of_bounds (by
    simp only [aaSVal_pos]
    norm_num [aaPS56] at h4a hm2pb ⊢
    linarith)
    (by simp only [aaSVal_pos]; norm_num [aaPS56] at h4b hm2pa ⊢; linarith)

theorem aaMem_Gchi1 (u : Fin 6 → ℝ) : aaMem u aaGchi1 gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2
    / Real.pi :=
    div_le_div_bound (by linarith) (by norm_num) hpi hm2a hp2
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 /
    50000000000000000000) :=
    div_le_div_bound (by norm_num) hpi (by norm_num) hm2b hp1
  unfold gchi1R aaGchi1
  exact aaMem_const_of_bounds (by simp only [aaSVal_pos]; norm_num [aaPS56] at hm2pa ⊢; linarith)
    (by simp only [aaSVal_pos]; norm_num [aaPS56] at hm2pb ⊢; linarith)

theorem aaMem_two (u : Fin 6 → ℝ) : aaMem u aaTwo 2 := by
  apply aaMem_const_of_bounds <;> simp only [aaSVal_pos] <;> norm_num [aaTwo, aaPS56,
    Nat.shiftLeft_eq]
theorem aaMem_three (u : Fin 6 → ℝ) : aaMem u aaThree 3 := by
  apply aaMem_const_of_bounds <;> simp only [aaSVal_pos] <;> norm_num [aaThree, aaPS56,
    Nat.shiftLeft_eq]
theorem aaMem_four (u : Fin 6 → ℝ) : aaMem u aaFour 4 := by
  apply aaMem_const_of_bounds <;> simp only [aaSVal_pos] <;> norm_num [aaFour, aaPS56,
    Nat.shiftLeft_eq]
theorem aaMem_negFour (u : Fin 6 → ℝ) : aaMem u aaNegFour (-4) := by
  apply aaMem_const_of_bounds <;> simp only [aaSVal_neg] <;> norm_num [aaNegFour, aaPS56,
    Nat.shiftLeft_eq]
private theorem aaMem_negHalf (u : Fin 6 → ℝ) : aaMem u aaNegHalf (-(1 / 2 : ℝ)) := by
  apply aaMem_const_of_bounds <;> simp only [aaSVal_neg] <;> norm_num [aaNegHalf, aaPS56,
    Nat.shiftLeft_eq]
private theorem aaMem_negOne (u : Fin 6 → ℝ) : aaMem u aaNegOne (-1) := by
  apply aaMem_const_of_bounds <;> simp only [aaSVal_neg] <;> norm_num [aaNegOne, aaPS56]

private theorem aaPackQR_spec_aux (num den : Nat) (hd : 0 < den) :
    |((num : ℝ) / (den : ℝ)) - ((Nat.div num den : Nat) : ℝ)| ≤
      ((Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) (Nat.succ Nat.zero) Nat.zero : Nat) : ℝ)
        := by
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hdm : num / den * den + num % den = num := Nat.div_add_mod' num den
  have hmlt : num % den < den := Nat.mod_lt num hd
  change |((num : ℝ) / (den : ℝ)) - ((num / den : Nat) : ℝ)| ≤
    ((Bool.casesOn (Nat.beq (num % den) 0) 1 0 : Nat) : ℝ)
  rw [abs_le]
  cases hrem : Nat.beq (num % den) 0
  · simp only [Nat.cast_one]
    have h1 : ((num / den : Nat) : ℝ) * (den : ℝ) ≤ (num : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self num den
    have h2 : (num : ℝ) ≤ (((num / den : Nat) : ℝ) + 1) * (den : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (by
        rw [Nat.add_mul, Nat.one_mul]
        calc num = num / den * den + num % den := hdm.symm
          _ < num / den * den + den := Nat.add_lt_add_left hmlt _))
    exact ⟨by linarith [(le_div_iff₀ hdR).mpr h1], by linarith [(div_le_iff₀ hdR).mpr h2]⟩
  · have hm0 : num % den = 0 := Nat.eq_of_beq_eq_true hrem
    have hEq : (num : ℝ) = ((num / den : Nat) : ℝ) * (den : ℝ) := by
      exact_mod_cast (by simpa [hm0] using hdm.symm : num = num / den * den)
    rw [hEq, mul_div_cancel_right₀ _ (ne_of_gt hdR)]; simp

private theorem aaPackNatPos_spec (n den : Nat) (hd : 0 < den) :
    ∃ (c : AASN) (e : Nat), aaPackNatPos n den = .const c e ∧
      |((n : ℝ) / (den : ℝ)) * (aaPS56 : ℝ) - aaSVal c| ≤ (e : ℝ) := by
  refine ⟨.pos (Nat.div (Nat.mul n aaPS56) den),
          Bool.casesOn (Nat.beq (Nat.mod (Nat.mul n aaPS56) den) Nat.zero) (Nat.succ Nat.zero)
            Nat.zero,
          rfl, ?_⟩
  rw [show (n : ℝ) / (den : ℝ) * (aaPS56 : ℝ) = ((Nat.mul n aaPS56 : Nat) : ℝ) / (den : ℝ) by
        rw [natMul_eq, Nat.cast_mul]; ring, aaSVal_pos]
  exact aaPackQR_spec_aux _ _ hd

private theorem aaPackNatNeg_spec (n den : Nat) (hd : 0 < den) :
    ∃ (c : AASN) (e : Nat), aaPackNatNeg n den = .const c e ∧
      |(-(n : ℝ) / (den : ℝ)) * (aaPS56 : ℝ) - aaSVal c| ≤ (e : ℝ) := by
  refine ⟨.neg (Nat.div (Nat.mul n aaPS56) den),
          Bool.casesOn (Nat.beq (Nat.mod (Nat.mul n aaPS56) den) Nat.zero) (Nat.succ Nat.zero)
            Nat.zero,
          rfl, ?_⟩
  rw [show (-(n : ℝ) / (den : ℝ)) * (aaPS56 : ℝ) = -(((Nat.mul n aaPS56 : Nat) : ℝ) / (den : ℝ)) by
        rw [natMul_eq, Nat.cast_mul]; ring, aaSVal_neg,
      show -(((Nat.mul n aaPS56 : Nat) : ℝ) / (den : ℝ)) - -((Nat.div (Nat.mul n aaPS56) den : Nat)
        : ℝ) =
        -(((Nat.mul n aaPS56 : Nat) : ℝ) / (den : ℝ) - ((Nat.div (Nat.mul n aaPS56) den : Nat) : ℝ))
          by ring, abs_neg]
  exact aaPackQR_spec_aux _ _ hd

private theorem aaPackQR_spec (q : QR) :
    ∃ (c : AASN) (e : Nat), aaPackQR q = .const c e ∧ |(qrVal q : ℝ) * (aaPS56 : ℝ) - aaSVal c| ≤ (e
      : ℝ) := by
  rcases q with ⟨n, d⟩
  have hden_pos : 0 < Nat.add d (Nat.succ Nat.zero) := Nat.succ_pos d
  have hden_R : ((Nat.add d (Nat.succ Nat.zero) : Nat) : ℝ) = (d : ℝ) + 1 := by
    change ((d + 1 : Nat) : ℝ) = _; push_cast; rfl
  rw [qrVal_eq_div, ← hden_R]
  cases n with
  | ofNat m => exact aaPackNatPos_spec m (Nat.add d (Nat.succ Nat.zero)) hden_pos
  | negSucc m =>
    have := aaPackNatNeg_spec (Nat.succ m) (Nat.add d (Nat.succ Nat.zero)) hden_pos
    simpa [aaPackQR, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using this

theorem aaMem_packQR (u : Fin 6 → ℝ) (q : QR) : aaMem u (aaPackQR q) (qrVal q : ℝ) := by
  obtain ⟨c, e, hEq, hB⟩ := aaPackQR_spec q
  rw [hEq]; exact hB

private theorem aaPackQRUp_ge (q : QR) : (qrVal q : ℝ) * (aaPS56 : ℝ) ≤ (aaPackQRUp q : ℝ) := by
  unfold aaPackQRUp
  set den : Nat := Nat.add q.d (Nat.succ Nat.zero)
  have hden_pos : 0 < den := by dsimp [den]; simp
  have hden_R : (den : ℝ) = (q.d : ℝ) + 1 := by dsimp [den]; simp
  rw [qrVal_eq_div, ← hden_R]
  cases hn : q.n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [show (n : ℝ) / (den : ℝ) * (aaPS56 : ℝ) = (Nat.shiftLeft n 56 : ℝ) / (den : ℝ) by
          rw [nat_shiftLeft_56_R]; ring]
    exact aaCeilDiv_ge (Nat.shiftLeft n 56) den hden_pos
  | negSucc n =>
    simp only [Int.cast_negSucc, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg den))
      (le_of_lt aaPS56_pos_R)

private theorem qrMid_val_R (lo hi : QR) : (qrVal (qrMid lo hi) : ℝ) = ((qrVal lo : ℝ) + (qrVal hi :
  ℝ)) / 2 := by
  have hq := qrMid_toQ lo hi; exact_mod_cast hq

private theorem qrRad_val_R (lo hi : QR) : (qrVal (qrRad lo hi) : ℝ) = ((qrVal hi : ℝ) - (qrVal lo :
  ℝ)) / 2 := by
  have hq := qrRad_toQ lo hi; exact_mod_cast hq

/-- Normalize a box coordinate using its midpoint and outward-rounded radius. -/
noncomputable def boxU (b : CBox6) (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  let m := ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2
  let w := (aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ) / (aaPS56 : ℝ)
  if w = 0 then 0 else (x i - m) / w

theorem boxU_spec {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    |boxU b x i| ≤ 1 ∧
    x i = ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 +
          ((aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ) / (aaPS56 : ℝ)) * boxU b x i := by
  have hxi := hx i
  change (qrVal (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (b.hi i) : ℝ) at hxi
  set m := ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2
  set r := ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2
  set w := (aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ) / (aaPS56 : ℝ)
  have hr_le_w : r ≤ w := by
    have hge := aaPackQRUp_ge (qrRad (b.lo i) (b.hi i))
    rw [qrRad_val_R] at hge
    exact (le_div_iff₀ aaPS56_pos_R).mpr hge
  have hxm : |x i - m| ≤ r := by rw [abs_le]; dsimp only [m, r]; constructor <;> linarith
  have hw0 : 0 ≤ w := le_trans (by dsimp [r]; linarith [hxi.1, hxi.2]) hr_le_w
  unfold boxU; dsimp only
  change |(if w = 0 then 0 else (x i - m) / w)| ≤ 1 ∧ x i = m + w * (if w = 0 then 0 else (x i - m)
    / w)
  by_cases hwz : w = 0
  · simp only [hwz, ↓reduceIte, abs_zero, zero_le_one, zero_mul, add_zero, true_and]
    rw [hwz] at hr_le_w; linarith [abs_nonpos_iff.mp (le_trans hxm hr_le_w)]
  · have hwp : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
    simp only [hwz, ↓reduceIte]
    exact ⟨by rw [abs_div, abs_of_pos hwp, div_le_one hwp]; exact le_trans hxm hr_le_w,
           by field_simp [hwz]; ring⟩

private theorem aaMem_mkAxis {u : Fin 6 → ℝ} (i : Fin 6) (c v : AASN) (e : Nat) (x : ℝ)
    (h : |x * (aaPS56 : ℝ) - (aaSVal c + aaSVal v * u i)| ≤ (e : ℝ)) :
    aaMem u (aaMkAxis i.val c v e) x := by
  fin_cases i <;>
    (dsimp only [aaMkAxis, aaMem, Fin.val_mk]
     simp only [aaSVal_zero, zero_mul, add_zero]
     exact h)

private theorem aaSqrBound_aux (c : AASN) (rlin e : Nat) (L eps v : ℝ)
    (hL : |L| ≤ (rlin : ℝ)) (heps : |eps| ≤ (e : ℝ))
    (hvP : v * (aaPS56 : ℝ) = aaSVal c + L + eps) :
    let w2 := Nat.mul rlin rlin
    let hW := Nat.shiftRight w2 1
    let c2 := aaSAdd (aaTrunc56 (aaSMul c c)) (.pos (Nat.shiftRight w2 57))
    |(v * v) * (aaPS56 : ℝ) - (aaSVal c2 + (2 * aaSVal c * L) / (aaPS56 : ℝ))| ≤
      2 + (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
            (Nat.add (Nat.mul (Nat.mul 2 rlin) e) (Nat.mul e e))) : ℝ) +
          (aaCeilShift56 hW : ℝ) := by
  set P : ℝ := (aaPS56 : ℝ)
  have hP : 0 < P := aaPS56_pos_R
  have hPne : P ≠ 0 := aaPS56_ne_R
  have hP_ge2 : (2 : ℝ) ≤ P := by norm_num [P, aaPS56]
  set rR : ℝ := (rlin : ℝ)
  set w2 := Nat.mul rlin rlin
  set hW := Nat.shiftRight w2 1
  set c2 := aaSAdd (aaTrunc56 (aaSMul c c)) (.pos (Nat.shiftRight w2 57))
  have hsq : (v * v) * P =
      (aaSVal c * aaSVal c) / P + (rR * rR) / (2 * P) + (2 * aaSVal c * L) / P +
      (2 * L * L - rR * rR) / (2 * P) +
      (2 * aaSVal c * eps + 2 * L * eps + eps * eps) / P := by
    have h2 : (v * v) * P = ((v * P) * (v * P)) / P := by field_simp [hPne]
    rw [h2, hvP]; field_simp [hPne]; ring
  have hf1 : |(aaSVal c * aaSVal c) / P - aaSVal (aaTrunc56 (aaSMul c c))| ≤ 1 := by
    rw [← aaSVal_sMul]; exact aaTrunc56_err _
  have hc2R : aaSVal c2 = aaSVal (aaTrunc56 (aaSMul c c)) + ((Nat.shiftRight w2 57 : Nat) : ℝ) := by
    simp [c2, aaSVal_sAdd]
  have hq_le : |(2 * L * L - rR * rR) / (2 * P)| ≤ (rR * rR) / (2 * P) := by
    have hL2 : 0 ≤ L * L ∧ L * L ≤ rR * rR := ⟨mul_self_nonneg L, by nlinarith [abs_le.mp hL]⟩
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * P)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  have hfl_eq : Nat.shiftRight w2 57 = w2 / (2 * aaPS56) := by
    rw [nat_shiftRight_eq_div_pow, show 2 ^ 57 = 2 * aaPS56 by norm_num [aaPS56]]
  have hfl_ge : ((Nat.shiftRight w2 57 : Nat) : ℝ) ≤ (rR * rR) / (2 * P) := by
    rw [hfl_eq, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * P)]
    have hcast : (((w2 / (2 * aaPS56)) * (2 * aaPS56) : Nat) : ℝ) ≤ (w2 : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self w2 (2 * aaPS56)
    dsimp only [w2, rR, P] at hcast ⊢; simp only [natMul_eq] at hcast ⊢; push_cast at hcast;
      linarith
  have hf2_tight :
      |(rR * rR) / (2 * P) - ((Nat.shiftRight w2 57 : Nat) : ℝ)| +
      |(2 * L * L - rR * rR) / (2 * P)| ≤ 1 + (aaCeilShift56 hW : ℝ) := by
    have hfl_hi : (rR * rR) / (2 * P) - ((Nat.shiftRight w2 57 : Nat) : ℝ) ≤ 1 := by
      rw [hfl_eq]
      have h := (nat_trunc_div_err w2 (2 * aaPS56) (by norm_num [aaPS56])).2
      dsimp only [w2, rR, P] at h ⊢; simp only [natMul_eq] at h ⊢; push_cast at h; linarith
    by_cases hW0 : hW = 0
    · have hw_le1 : w2 ≤ 1 := by
        dsimp only [hW] at hW0; rw [nat_shiftRight_eq_div_pow] at hW0; omega
      have hrr : rR * rR ≤ 1 := by
        have : (w2 : ℝ) ≤ 1 := by exact_mod_cast hw_le1
        dsimp only [w2, rR] at this ⊢; simp only [natMul_eq] at this; push_cast at this; linarith
      have h1P : (rR * rR) / (2 * P) ≤ 1 / 4 := by
        calc (rR * rR) / (2 * P) ≤ 1 / (2 * P) := div_le_div_of_nonneg_right hrr (by linarith)
          _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hc0 : (0 : ℝ) ≤ (aaCeilShift56 hW : ℝ) := Nat.cast_nonneg _
      have hf2_le : |(rR * rR) / (2 * P) - ((Nat.shiftRight w2 57 : Nat) : ℝ)| ≤ (rR * rR) / (2 * P)
        := by
        rw [abs_of_nonneg (by linarith [hfl_ge])]
        have : (0 : ℝ) ≤ ((Nat.shiftRight w2 57 : Nat) : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    · have hhw : (rR * rR) / 2 ≤ (hW : ℝ) + 1 / 2 := by
        dsimp only [hW]; rw [nat_shiftRight_eq_div_pow]; norm_num
        have hdm := Nat.div_add_mod' w2 2; have hmlt := Nat.mod_lt w2 (by decide : 0 < 2)
        have hcast : (w2 : ℝ) ≤ ((w2 / 2 * 2 + 1 : Nat) : ℝ) := by exact_mod_cast (show w2 ≤ w2 / 2
          * 2 + 1 by omega)
        change ((Nat.mul rlin rlin : Nat) : ℝ) ≤
          ((Nat.mul rlin rlin / 2 * 2 + 1 : Nat) : ℝ) at hcast
        rw [natMul_eq] at hcast
        push_cast at hcast
        change (rR * rR) / 2 ≤ ((Nat.mul rlin rlin / 2 : Nat) : ℝ) + 1 / 2
        rw [natMul_eq]; push_cast [rR]; linarith
      have hcs : (hW : ℝ) / P + 1 / (2 * P) ≤ (aaCeilShift56 hW : ℝ) := by
        unfold aaCeilShift56
        rw [show Nat.beq hW 0 = false by cases hbq : Nat.beq hW 0 with | false => rfl | true =>
          exact absurd (Nat.eq_of_beq_eq_true hbq) hW0]
        simp only [nat_shiftRight_eq_div_pow, show 2 ^ 56 = aaPS56 by norm_num [aaPS56],
          natAdd_eq, Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_add, Nat.cast_one]
        have hdm := Nat.div_add_mod' hW aaPS56; have hmlt := Nat.mod_lt hW (by norm_num [aaPS56] : 0
          < aaPS56)
        have hleR : (hW : ℝ) + 1 ≤ (((hW / aaPS56 : Nat) : ℝ) + 1) * P := by
          dsimp only [P]
          have hnat : hW + 1 ≤ (hW / aaPS56 + 1) * aaPS56 := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          exact_mod_cast hnat
        have hdiv := (div_le_iff₀ hP).mpr hleR
        have hadd : ((hW : ℝ) + 1) / P = (hW : ℝ) / P + 1 / P := add_div _ _ _
        have h12 : 1 / (2 * P) ≤ 1 / P := by rw [div_le_div_iff₀ (by linarith) hP]; linarith
        linarith
      have hww_le : (rR * rR) / (2 * P) ≤ (hW : ℝ) / P + 1 / (2 * P) := by
        have hdiv := div_le_div_of_nonneg_right hhw (le_of_lt hP)
        rw [add_div, show (1 : ℝ) / 2 / P = 1 / (2 * P) by ring, show (rR * rR) / 2 / P = (rR * rR)
          / (2 * P) by ring] at hdiv
        exact hdiv
      rw [abs_of_nonneg (by linarith [hfl_ge])]
      linarith
  have hl_err : |(2 * aaSVal c * eps + 2 * L * eps + eps * eps) / P| ≤
      (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
        (Nat.add (Nat.mul (Nat.mul 2 rlin) e) (Nat.mul e e))) : ℝ) := by
    have hnum : |2 * aaSVal c * eps + 2 * L * eps + eps * eps| ≤
        ((Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
          (Nat.add (Nat.mul (Nat.mul 2 rlin) e) (Nat.mul e e)) : Nat) : ℝ) := by
      simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, aaAbs_R]
      have h1 : |2 * aaSVal c * eps| ≤ 2 * |aaSVal c| * (e : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left heps (by positivity)
      have h2 : |2 * L * eps| ≤ 2 * rR * (e : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) heps (abs_nonneg _) (by
          positivity)
      have h3 : |eps * eps| ≤ (e : ℝ) * (e : ℝ) := by
        rw [abs_mul]; exact mul_le_mul heps heps (abs_nonneg _) (Nat.cast_nonneg e)
      rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
    rw [abs_div, abs_of_pos hP]
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hP)) (aaCeilShift56_ge _)
  have hdiff : (v * v) * P - (aaSVal c2 + (2 * aaSVal c * L) / P) =
      ((aaSVal c * aaSVal c) / P - aaSVal (aaTrunc56 (aaSMul c c))) +
      ((rR * rR) / (2 * P) - ((Nat.shiftRight w2 57 : Nat) : ℝ)) +
      (2 * L * L - rR * rR) / (2 * P) +
      (2 * aaSVal c * eps + 2 * L * eps + eps * eps) / P := by rw [hsq, hc2R]; ring
  dsimp only; rw [hdiff]
  have hf1' := abs_le.mp hf1; have hl' := abs_le.mp hl_err
  rw [abs_le]
  constructor <;> linarith [hf1'.1, hf1'.2, hl'.1, hl'.2, hf2_tight,
    le_abs_self ((rR * rR) / (2 * P) - ((Nat.shiftRight w2 57 : Nat) : ℝ)),
    neg_le_abs ((rR * rR) / (2 * P) - ((Nat.shiftRight w2 57 : Nat) : ℝ)),
    le_abs_self ((2 * L * L - rR * rR) / (2 * P)),
    neg_le_abs ((2 * L * L - rR * rR) / (2 * P))]

theorem aaMem_var {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    aaMem (boxU b x) (aaVar i.val (b.lo i) (b.hi i)) (x i) := by
  obtain ⟨c, e, hEq, hce⟩ := aaPackQR_spec (qrMid (b.lo i) (b.hi i))
  rw [qrMid_val_R] at hce
  have hu := (boxU_spec hx i).2
  set w := (aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ)
  have h1 := congrArg (· * (aaPS56 : ℝ)) hu
  rw [add_mul, show w / (aaPS56 : ℝ) * boxU b x i * (aaPS56 : ℝ) = w * boxU b x i by
        rw [mul_right_comm, div_mul_cancel₀ _ aaPS56_ne_R]] at h1
  unfold aaVar; rw [hEq]; dsimp only
  apply aaMem_mkAxis i c (.pos (aaPackQRUp (qrRad (b.lo i) (b.hi i)))) e (x i)
  rw [aaSVal_pos, show x i * (aaPS56 : ℝ) - (aaSVal c + w * boxU b x i) =
      ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 * (aaPS56 : ℝ) - aaSVal c by linarith]
  exact hce

theorem aaMem_sqrVar {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    aaMem (boxU b x) (aaSqrVar i.val (b.lo i) (b.hi i)) (x i * x i) := by
  obtain ⟨c, e, hEq, hce⟩ := aaPackQR_spec (qrMid (b.lo i) (b.hi i))
  rw [qrMid_val_R] at hce
  obtain ⟨hu_abs, hu_eq⟩ := boxU_spec hx i
  set wN : Nat := aaPackQRUp (qrRad (b.lo i) (b.hi i))
  set ui : ℝ := boxU b x i
  set eps : ℝ := ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 * (aaPS56 : ℝ) - aaSVal c
  have hxiP : x i * (aaPS56 : ℝ) = aaSVal c + (wN : ℝ) * ui + eps := by
    rw [hu_eq, add_mul, show ((wN : ℝ) / (aaPS56 : ℝ)) * ui * (aaPS56 : ℝ) = (wN : ℝ) * ui by
          rw [mul_right_comm, div_mul_cancel₀ _ aaPS56_ne_R]]
    dsimp only [eps]; linarith
  have hL : |(wN : ℝ) * ui| ≤ (wN : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg wN)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg wN) hu_abs
  have hb := aaSqrBound_aux c wN e ((wN : ℝ) * ui) eps (x i) hL hce hxiP
  have hf3 : |(2 * aaSVal c * ((wN : ℝ) * ui)) / (aaPS56 : ℝ) - aaSVal (aaMul2Trunc56 c (.pos wN)) *
    ui| ≤ 1 := by
    have h0 := aaMul2Trunc56_err c (.pos wN)
    rw [aaSVal_pos] at h0
    rw [show (2 * aaSVal c * ((wN : ℝ) * ui)) / (aaPS56 : ℝ) - aaSVal (aaMul2Trunc56 c (.pos wN)) *
      ui =
        ((2 * aaSVal c * (wN : ℝ)) / (aaPS56 : ℝ) - aaSVal (aaMul2Trunc56 c (.pos wN))) * ui by
          ring, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)) (by linarith [hu_abs])
  unfold aaSqrVar; rw [hEq]; dsimp only
  apply aaMem_mkAxis i _ _ _ (x i * x i)
  change |(x i * x i) * (aaPS56 : ℝ) - (aaSVal (aaSAdd (aaTrunc56 (aaSMul c c)) (.pos
    (Nat.shiftRight (Nat.mul wN wN) 57))) +
      aaSVal (aaMul2Trunc56 c (.pos wN)) * ui)| ≤
    ((Nat.add 3 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
      (Nat.add (Nat.mul 2 (Nat.mul wN e)) (Nat.mul e e)))) (aaCeilShift56 (Nat.shiftRight (Nat.mul
        wN wN) 1))) : Nat) : ℝ)
  have hcast : ((Nat.add 3 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
      (Nat.add (Nat.mul 2 (Nat.mul wN e)) (Nat.mul e e)))) (aaCeilShift56 (Nat.shiftRight (Nat.mul
        wN wN) 1))) : Nat) : ℝ) =
      3 + (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
        (Nat.add (Nat.mul (Nat.mul 2 wN) e) (Nat.mul e e))) : ℝ) +
        (aaCeilShift56 (Nat.shiftRight (Nat.mul wN wN) 1) : ℝ) := by
    have ha : Nat.mul 2 (Nat.mul wN e) = Nat.mul (Nat.mul 2 wN) e := by simp [mul_assoc]
    rw [ha]; simp only [natAdd_eq, Nat.cast_add, Nat.cast_ofNat]; ring
  rw [hcast]
  have hb' := abs_le.mp hb; have hf3' := abs_le.mp hf3
  rw [abs_le]; constructor <;> linarith

theorem aaVarAndSqr_eq (i : Nat) (lo hi : QR) :
    aaVarAndSqr i lo hi = (aaVar i lo hi, aaSqrVar i lo hi) := by
  unfold aaVarAndSqr aaVar aaSqrVar
  cases aaPackQR (qrMid lo hi) <;> rfl

/-! ## 4. Soundness of `aaScale*`, `aaAdd`, `aaSub`, `aaMul`, `aaSqr`, and `aaInvPos` -/

theorem aaMem_scale2 {u : Fin 6 → ℝ} {X : AA6} {v : ℝ} (hv : aaMem u X v) :
    aaMem u (aaScale2 X) (2 * v) := by
  cases X <;> simp only [aaScale2, aaMem, aaSVal_sAdd2, natAdd_eq, Nat.cast_add] at hv ⊢ <;>
    (rw [abs_le] at hv ⊢; constructor <;> linarith)

theorem aaMem_scale3 {u : Fin 6 → ℝ} {X : AA6} {v : ℝ} (hv : aaMem u X v) :
    aaMem u (aaScale3 X) (3 * v) := by
  cases X <;> simp only [aaScale3, aaMem, aaSVal_sAdd3, natAdd_eq, Nat.cast_add] at hv ⊢ <;>
    (rw [abs_le] at hv ⊢; constructor <;> linarith)

theorem aaMem_scale4 {u : Fin 6 → ℝ} {X : AA6} {v : ℝ} (hv : aaMem u X v) :
    aaMem u (aaScale4 X) (4 * v) := by
  cases X <;> simp only [aaScale4, aaMem, aaSVal_sAdd4, nat_shiftLeft_2_R] at hv ⊢ <;>
    (rw [abs_le] at hv ⊢; constructor <;> linarith)

theorem aaMem_scaleNeg4 {u : Fin 6 → ℝ} {X : AA6} {v : ℝ} (hv : aaMem u X v) :
    aaMem u (aaScaleNeg4 X) (-4 * v) := by
  cases X <;> simp only [aaScaleNeg4, aaMem, aaSVal_sNeg4, nat_shiftLeft_2_R] at hv ⊢ <;>
    (rw [abs_le] at hv ⊢; constructor <;> linarith)

theorem aaMem_add {u : Fin 6 → ℝ} {X Y : AA6} {x y : ℝ}
    (hx : aaMem u X x) (hy : aaMem u Y y) : aaMem u (aaAdd X Y) (x + y) := by
  cases X <;> cases Y <;>
    simp only [aaAdd, aaMem, aaSVal_sAdd, natAdd_eq, Nat.cast_add] at hx hy ⊢ <;>
    (rw [abs_le] at hx hy ⊢; constructor <;> linarith)

theorem aaMem_sub {u : Fin 6 → ℝ} {X Y : AA6} {x y : ℝ}
    (hx : aaMem u X x) (hy : aaMem u Y y) : aaMem u (aaSub X Y) (x - y) := by
  cases X <;> cases Y <;>
    simp only [aaSub, aaMem, aaSVal_sSub, aaSVal_sNeg, natAdd_eq, Nat.cast_add] at hx hy ⊢ <;>
    (rw [abs_le] at hx hy ⊢; constructor <;> linarith)

private theorem aaMem_mulCA_sound {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {kc yc y0 y1 y2 y3 y4 y5 : AASN} {ke ye : Nat} {x y : ℝ}
    (hx : aaMem u (.const kc ke) x)
    (hy : aaMem u (.aff yc y0 y1 y2 y3 y4 y5 ye) y) :
    aaMem u (aaMulCA kc ke yc y0 y1 y2 y3 y4 y5 ye) (x * y) := by
  set P : ℝ := (aaPS56 : ℝ); have hP : 0 < P := aaPS56_pos_R; have hPne : P ≠ 0 := aaPS56_ne_R
  rw [aaMem_const_iff] at hx; rw [aaMem_aff_iff] at hy
  set ex := x * P - aaSVal kc; set ly := aaLin u y0 y1 y2 y3 y4 y5; set ey := y * P - (aaSVal yc +
    ly)
  have hx' : |ex| ≤ (ke : ℝ) := hx
  have hy' : |ey| ≤ (ye : ℝ) := by dsimp [ey, ly, aaLin, P]; convert hy using 2; ring
  have hprod : (x * y) * P =
      (aaSVal kc * aaSVal yc) / P +
      ((aaSVal kc * aaSVal y0) / P * u 0 + (aaSVal kc * aaSVal y1) / P * u 1 +
       (aaSVal kc * aaSVal y2) / P * u 2 + (aaSVal kc * aaSVal y3) / P * u 3 +
       (aaSVal kc * aaSVal y4) / P * u 4 + (aaSVal kc * aaSVal y5) / P * u 5) +
      (aaSVal kc * ey + ex * (aaSVal yc + ly + ey)) / P := by
    have h3 : (x * y) * P = ((x * P) * (y * P)) / P := by field_simp [hPne]
    rw [h3, show x * P = aaSVal kc + ex by dsimp [ex]; ring,
            show y * P = aaSVal yc + ly + ey by dsimp [ey]; ring]
    dsimp [ly, aaLin]; ring
  have hfc := aaMulTrunc56_err kc yc
  have hfu : ∀ (yk : AASN) (i : Fin 6),
      |(aaSVal kc * aaSVal yk) / P * u i - aaSVal (aaMulTrunc56 kc yk) * u i| ≤ 1 := fun yk i => by
    rw [show (aaSVal kc * aaSVal yk) / P * u i - aaSVal (aaMulTrunc56 kc yk) * u i =
        ((aaSVal kc * aaSVal yk) / P - aaSVal (aaMulTrunc56 kc yk)) * u i by ring, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (aaMulTrunc56_err kc yk) (abs_nonneg _))
      (by linarith [hu i])
  have hf0 := hfu y0 0; have hf1 := hfu y1 1; have hf2 := hfu y2 2
  have hf3 := hfu y3 3; have hf4 := hfu y4 4; have hf5 := hfu y5 5
  have hly := aaLin_abs_le hu y0 y1 y2 y3 y4 y5
  have hry : |aaSVal yc + ly + ey| ≤ (aaAbs yc : ℝ) + (ye : ℝ) + (aaLinAbs y0 y1 y2 y3 y4 y5 : ℝ) :=
    by
    rw [aaAbs_R]; rw [abs_le] at hly hy' ⊢
    constructor <;> linarith [le_abs_self (aaSVal yc), neg_le_abs (aaSVal yc)]
  set nlN : Nat := Nat.add (Nat.mul (aaAbs kc) ye) (Nat.mul ke (Nat.add (aaAbs yc) (Nat.add ye
    (aaLinAbs y0 y1 y2 y3 y4 y5))))
  have hc : |(aaSVal kc * ey + ex * (aaSVal yc + ly + ey)) / P| ≤ (aaCeilShift56 nlN : ℝ) := by
    have hnl : |aaSVal kc * ey + ex * (aaSVal yc + ly + ey)| ≤ (nlN : ℝ) := by
      dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, aaAbs_R]
      have h1 : |aaSVal kc * ey| ≤ |aaSVal kc| * (ye : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
      have h2 : |ex * (aaSVal yc + ly + ey)| ≤ (ke : ℝ) * (|aaSVal yc| + (ye : ℝ) + (aaLinAbs y0 y1
        y2 y3 y4 y5 : ℝ)) := by
        rw [abs_mul]; rw [aaAbs_R] at hry; exact mul_le_mul hx' hry (abs_nonneg _) (Nat.cast_nonneg
          _)
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    rw [abs_div, abs_of_pos hP]; exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP))
      (aaCeilShift56_ge nlN)
  unfold aaMulCA; simp only [aaMem_aff_iff]
  change |(x * y) * P - (aaSVal (aaMulTrunc56 kc yc) + aaSVal (aaMulTrunc56 kc y0) * u 0 +
      aaSVal (aaMulTrunc56 kc y1) * u 1 + aaSVal (aaMulTrunc56 kc y2) * u 2 +
      aaSVal (aaMulTrunc56 kc y3) * u 3 + aaSVal (aaMulTrunc56 kc y4) * u 4 +
      aaSVal (aaMulTrunc56 kc y5) * u 5)| ≤ ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ)
  rw [show (x * y) * P - (aaSVal (aaMulTrunc56 kc yc) + aaSVal (aaMulTrunc56 kc y0) * u 0 +
      aaSVal (aaMulTrunc56 kc y1) * u 1 + aaSVal (aaMulTrunc56 kc y2) * u 2 +
      aaSVal (aaMulTrunc56 kc y3) * u 3 + aaSVal (aaMulTrunc56 kc y4) * u 4 +
      aaSVal (aaMulTrunc56 kc y5) * u 5) =
      ((aaSVal kc * aaSVal yc) / P - aaSVal (aaMulTrunc56 kc yc)) +
      ((aaSVal kc * aaSVal y0) / P * u 0 - aaSVal (aaMulTrunc56 kc y0) * u 0) +
      ((aaSVal kc * aaSVal y1) / P * u 1 - aaSVal (aaMulTrunc56 kc y1) * u 1) +
      ((aaSVal kc * aaSVal y2) / P * u 2 - aaSVal (aaMulTrunc56 kc y2) * u 2) +
      ((aaSVal kc * aaSVal y3) / P * u 3 - aaSVal (aaMulTrunc56 kc y3) * u 3) +
      ((aaSVal kc * aaSVal y4) / P * u 4 - aaSVal (aaMulTrunc56 kc y4) * u 4) +
      ((aaSVal kc * aaSVal y5) / P * u 5 - aaSVal (aaMulTrunc56 kc y5) * u 5) +
      (aaSVal kc * ey + ex * (aaSVal yc + ly + ey)) / P by rw [hprod]; ring]
  rw [show ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ) = 7 + (aaCeilShift56 nlN : ℝ) by
    rw [natAdd_eq]
    push_cast
    rfl]
  rw [abs_le] at hfc hf0 hf1 hf2 hf3 hf4 hf5 hc ⊢; constructor <;> linarith

theorem aaMem_mul {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X Y : AA6} {x y : ℝ} (hx : aaMem u X x) (hy : aaMem u Y y) :
    aaMem u (aaMul X Y) (x * y) := by
  set P : ℝ := (aaPS56 : ℝ); have hP : 0 < P := aaPS56_pos_R; have hPne : P ≠ 0 := aaPS56_ne_R
  cases X with
  | const xc xe =>
    cases Y with
    | const yc ye =>
      unfold aaMul; dsimp only [aaMulCC]; rw [aaMem_const_iff] at hx hy ⊢
      set ex := x * P - aaSVal xc; set ey := y * P - aaSVal yc
      have hprod : (x * y) * P = (aaSVal xc * aaSVal yc) / P + (aaSVal xc * ey + aaSVal yc * ex + ex
        * ey) / P := by
        have h3 : (x * y) * P = ((x * P) * (y * P)) / P := by field_simp [hPne]
        rw [h3, show x * P = aaSVal xc + ex by dsimp [ex]; ring, show y * P = aaSVal yc + ey by
          dsimp [ey]; ring]; ring
      have hf := aaMulTrunc56_err xc yc
      set nlN : Nat := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe)) (Nat.mul xe
        ye)
      have hc : |(aaSVal xc * ey + aaSVal yc * ex + ex * ey) / P| ≤ (aaCeilShift56 nlN : ℝ) := by
        have hnl : |aaSVal xc * ey + aaSVal yc * ex + ex * ey| ≤ (nlN : ℝ) := by
          dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, aaAbs_R]
          have h1 : |aaSVal xc * ey| ≤ |aaSVal xc| * (ye : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
          have h2 : |aaSVal yc * ex| ≤ |aaSVal yc| * (xe : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
          have h3 : |ex * ey| ≤ (xe : ℝ) * (ye : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul hx hy (abs_nonneg _) (Nat.cast_nonneg _)
          rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
        rw [abs_div, abs_of_pos hP]; exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP))
          (aaCeilShift56_ge nlN)
      change |(x * y) * P - aaSVal (aaMulTrunc56 xc yc)| ≤ ((Nat.add 1 (aaCeilShift56 nlN) : Nat) :
        ℝ)
      rw [show (x * y) * P - aaSVal (aaMulTrunc56 xc yc) =
          ((aaSVal xc * aaSVal yc) / P - aaSVal (aaMulTrunc56 xc yc)) +
          (aaSVal xc * ey + aaSVal yc * ex + ex * ey) / P by rw [hprod]; ring]
      rw [show ((Nat.add 1 (aaCeilShift56 nlN) : Nat) : ℝ) = 1 + (aaCeilShift56 nlN : ℝ) by
        rw [natAdd_eq]
        push_cast
        rfl]
      rw [abs_le] at hf hc ⊢; constructor <;> linarith
    | aff yc y0 y1 y2 y3 y4 y5 ye => exact aaMem_mulCA_sound hu hx hy
  | aff xc x0 x1 x2 x3 x4 x5 xe =>
    cases Y with
    | const yc ye => rw [mul_comm]; exact aaMem_mulCA_sound hu hy hx
    | aff yc y0 y1 y2 y3 y4 y5 ye =>
      unfold aaMul; dsimp only; rw [aaMem_aff_iff] at hx hy ⊢
      set lx := aaLin u x0 x1 x2 x3 x4 x5; set ly := aaLin u y0 y1 y2 y3 y4 y5
      set ex := x * P - (aaSVal xc + lx); set ey := y * P - (aaSVal yc + ly)
      have hx' : |ex| ≤ (xe : ℝ) := by dsimp [ex, lx, aaLin, P]; convert hx using 2; ring
      have hy' : |ey| ≤ (ye : ℝ) := by dsimp [ey, ly, aaLin, P]; convert hy using 2; ring
      have hprod : (x * y) * P =
          (aaSVal xc * aaSVal yc) / P +
          ((aaSVal xc * aaSVal y0 + aaSVal yc * aaSVal x0) / P * u 0 +
           (aaSVal xc * aaSVal y1 + aaSVal yc * aaSVal x1) / P * u 1 +
           (aaSVal xc * aaSVal y2 + aaSVal yc * aaSVal x2) / P * u 2 +
           (aaSVal xc * aaSVal y3 + aaSVal yc * aaSVal x3) / P * u 3 +
           (aaSVal xc * aaSVal y4 + aaSVal yc * aaSVal x4) / P * u 4 +
           (aaSVal xc * aaSVal y5 + aaSVal yc * aaSVal x5) / P * u 5) +
          (aaSVal xc * ey + aaSVal yc * ex + (lx + ex) * (ly + ey)) / P := by
        have h3 : (x * y) * P = ((x * P) * (y * P)) / P := by field_simp [hPne]
        rw [h3, show x * P = aaSVal xc + (lx + ex) by dsimp [ex]; ring,
                show y * P = aaSVal yc + (ly + ey) by dsimp [ey]; ring]
        dsimp [lx, ly, aaLin]; ring
      have hfc := aaMulTrunc56_err xc yc
      have herr_pair : ∀ (xk yk : AASN) (i : Fin 6),
          |(aaSVal xc * aaSVal yk + aaSVal yc * aaSVal xk) / P * u i -
           aaSVal (aaMulAddTrunc56 xc yk yc xk) * u i| ≤ 1 := fun xk yk i => by
        rw [show (aaSVal xc * aaSVal yk + aaSVal yc * aaSVal xk) / P * u i -
            aaSVal (aaMulAddTrunc56 xc yk yc xk) * u i =
            ((aaSVal xc * aaSVal yk + aaSVal yc * aaSVal xk) / P -
              aaSVal (aaMulAddTrunc56 xc yk yc xk)) * u i by ring, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (aaMulAddTrunc56_err xc yk yc xk) (abs_nonneg _))
          (by linarith [hu i])
      have hf0 := herr_pair x0 y0 0; have hf1 := herr_pair x1 y1 1; have hf2 := herr_pair x2 y2 2
      have hf3 := herr_pair x3 y3 3; have hf4 := herr_pair x4 y4 4; have hf5 := herr_pair x5 y5 5
      have hlx := aaLin_abs_le hu x0 x1 x2 x3 x4 x5; have hly := aaLin_abs_le hu y0 y1 y2 y3 y4 y5
      have hrx : |lx + ex| ≤ (xe : ℝ) + (aaLinAbs x0 x1 x2 x3 x4 x5 : ℝ) := by
        rw [abs_le] at hlx hx' ⊢; constructor <;> linarith
      have hry : |ly + ey| ≤ (ye : ℝ) + (aaLinAbs y0 y1 y2 y3 y4 y5 : ℝ) := by
        rw [abs_le] at hly hy' ⊢; constructor <;> linarith
      set nlN : Nat := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe))
        (Nat.mul (Nat.add xe (aaLinAbs x0 x1 x2 x3 x4 x5)) (Nat.add ye (aaLinAbs y0 y1 y2 y3 y4
          y5)))
      have hc : |(aaSVal xc * ey + aaSVal yc * ex + (lx + ex) * (ly + ey)) / P| ≤ (aaCeilShift56 nlN
        : ℝ) := by
        have hnl : |aaSVal xc * ey + aaSVal yc * ex + (lx + ex) * (ly + ey)| ≤ (nlN : ℝ) := by
          dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, aaAbs_R]
          have h1 : |aaSVal xc * ey| ≤ |aaSVal xc| * (ye : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
          have h2 : |aaSVal yc * ex| ≤ |aaSVal yc| * (xe : ℝ) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
          have h3 : |(lx + ex) * (ly + ey)| ≤ ((xe : ℝ) + (aaLinAbs x0 x1 x2 x3 x4 x5 : ℝ)) * ((ye :
            ℝ) + (aaLinAbs y0 y1 y2 y3 y4 y5 : ℝ)) := by
            rw [abs_mul]; exact mul_le_mul hrx hry (abs_nonneg _) (by positivity)
          rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
        rw [abs_div, abs_of_pos hP]; exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP))
          (aaCeilShift56_ge nlN)
      change |(x * y) * P - (aaSVal (aaMulTrunc56 xc yc) +
          aaSVal (aaMulAddTrunc56 xc y0 yc x0) * u 0 +
          aaSVal (aaMulAddTrunc56 xc y1 yc x1) * u 1 +
          aaSVal (aaMulAddTrunc56 xc y2 yc x2) * u 2 +
          aaSVal (aaMulAddTrunc56 xc y3 yc x3) * u 3 +
          aaSVal (aaMulAddTrunc56 xc y4 yc x4) * u 4 +
          aaSVal (aaMulAddTrunc56 xc y5 yc x5) * u 5)| ≤ ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ)
      rw [show (x * y) * P - (aaSVal (aaMulTrunc56 xc yc) +
          aaSVal (aaMulAddTrunc56 xc y0 yc x0) * u 0 +
          aaSVal (aaMulAddTrunc56 xc y1 yc x1) * u 1 +
          aaSVal (aaMulAddTrunc56 xc y2 yc x2) * u 2 +
          aaSVal (aaMulAddTrunc56 xc y3 yc x3) * u 3 +
          aaSVal (aaMulAddTrunc56 xc y4 yc x4) * u 4 +
          aaSVal (aaMulAddTrunc56 xc y5 yc x5) * u 5) =
          ((aaSVal xc * aaSVal yc) / P - aaSVal (aaMulTrunc56 xc yc)) +
          ((aaSVal xc * aaSVal y0 + aaSVal yc * aaSVal x0) / P * u 0 - aaSVal (aaMulAddTrunc56 xc y0
            yc x0) * u 0) +
          ((aaSVal xc * aaSVal y1 + aaSVal yc * aaSVal x1) / P * u 1 - aaSVal (aaMulAddTrunc56 xc y1
            yc x1) * u 1) +
          ((aaSVal xc * aaSVal y2 + aaSVal yc * aaSVal x2) / P * u 2 - aaSVal (aaMulAddTrunc56 xc y2
            yc x2) * u 2) +
          ((aaSVal xc * aaSVal y3 + aaSVal yc * aaSVal x3) / P * u 3 - aaSVal (aaMulAddTrunc56 xc y3
            yc x3) * u 3) +
          ((aaSVal xc * aaSVal y4 + aaSVal yc * aaSVal x4) / P * u 4 - aaSVal (aaMulAddTrunc56 xc y4
            yc x4) * u 4) +
          ((aaSVal xc * aaSVal y5 + aaSVal yc * aaSVal x5) / P * u 5 - aaSVal (aaMulAddTrunc56 xc y5
            yc x5) * u 5) +
          (aaSVal xc * ey + aaSVal yc * ex + (lx + ex) * (ly + ey)) / P by rw [hprod]; ring]
      rw [show ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ) = 7 + (aaCeilShift56 nlN : ℝ) by
        rw [natAdd_eq]
        push_cast
        rfl]
      rw [abs_le] at hfc hf0 hf1 hf2 hf3 hf4 hf5 hc ⊢; constructor <;> linarith

theorem aaMem_sqr {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X : AA6} {x : ℝ} (hx : aaMem u X x) : aaMem u (aaSqr X) (x * x) := by
  set P : ℝ := (aaPS56 : ℝ); have hP : 0 < P := aaPS56_pos_R; have hPne : P ≠ 0 := aaPS56_ne_R
  cases X with
  | const xc xe =>
    unfold aaSqr; dsimp only; rw [aaMem_const_iff] at hx ⊢
    set ex := x * P - aaSVal xc
    have hprod : (x * x) * P = (aaSVal xc * aaSVal xc) / P + (2 * aaSVal xc * ex + ex * ex) / P :=
      by
      have h3 : (x * x) * P = ((x * P) * (x * P)) / P := by field_simp [hPne]
      rw [h3, show x * P = aaSVal xc + ex by dsimp [ex]; ring]; ring
    have hf := aaMulTrunc56_err xc xc
    set nlN : Nat := Nat.add (Nat.mul (Nat.mul 2 (aaAbs xc)) xe) (Nat.mul xe xe)
    have hc : |(2 * aaSVal xc * ex + ex * ex) / P| ≤ (aaCeilShift56 nlN : ℝ) := by
      have hnl : |2 * aaSVal xc * ex + ex * ex| ≤ (nlN : ℝ) := by
        dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, aaAbs_R]
        have h1 : |2 * aaSVal xc * ex| ≤ 2 * |aaSVal xc| * (xe : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left hx (by positivity)
        have h2 : |ex * ex| ≤ (xe : ℝ) * (xe : ℝ) := by
          rw [abs_mul]; exact mul_le_mul hx hx (abs_nonneg _) (Nat.cast_nonneg _)
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      rw [abs_div, abs_of_pos hP]; exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP))
        (aaCeilShift56_ge nlN)
    change |(x * x) * P - aaSVal (aaMulTrunc56 xc xc)| ≤ ((Nat.add 1 (aaCeilShift56 nlN) : Nat) : ℝ)
    rw [show (x * x) * P - aaSVal (aaMulTrunc56 xc xc) =
        ((aaSVal xc * aaSVal xc) / P - aaSVal (aaMulTrunc56 xc xc)) +
        (2 * aaSVal xc * ex + ex * ex) / P by rw [hprod]; ring]
    rw [show ((Nat.add 1 (aaCeilShift56 nlN) : Nat) : ℝ) = 1 + (aaCeilShift56 nlN : ℝ) by
      rw [natAdd_eq]
      push_cast
      rfl]
    rw [abs_le] at hf hc ⊢; constructor <;> linarith
  | aff xc x0 x1 x2 x3 x4 x5 xe =>
    unfold aaSqr; dsimp only; rw [aaMem_aff_iff] at hx ⊢
    set L := aaLin u x0 x1 x2 x3 x4 x5
    set ex := x * P - (aaSVal xc + L)
    set rlin : Nat := aaLinAbs x0 x1 x2 x3 x4 x5
    have heps : |ex| ≤ (xe : ℝ) := by dsimp [ex, L, aaLin, P]; convert hx using 2; ring
    have hL : |L| ≤ (rlin : ℝ) := aaLin_abs_le hu x0 x1 x2 x3 x4 x5
    have hxP : x * P = aaSVal xc + L + ex := by dsimp [ex]; ring
    have hbase := aaSqrBound_aux xc rlin xe L ex x hL heps hxP
    have hc_eq : AASN.pos (Nat.shiftRight (Nat.mul (aaAbs xc) (aaAbs xc)) 56) = aaTrunc56 (aaSMul xc
      xc) := by
      cases xc <;> simp [aaAbs, aaSMul, aaTrunc56]
    have hfu : ∀ (xk : AASN) (i : Fin 6),
        |(2 * aaSVal xc * aaSVal xk) / P * u i - aaSVal (aaMul2Trunc56 xc xk) * u i| ≤ 1 := fun xk i
          => by
      rw [show (2 * aaSVal xc * aaSVal xk) / P * u i - aaSVal (aaMul2Trunc56 xc xk) * u i =
          ((2 * aaSVal xc * aaSVal xk) / P - aaSVal (aaMul2Trunc56 xc xk)) * u i by ring, abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (aaMul2Trunc56_err xc xk) (abs_nonneg _)) (by
        linarith [hu i])
    have hf0 := hfu x0 0; have hf1 := hfu x1 1; have hf2 := hfu x2 2
    have hf3 := hfu x3 3; have hf4 := hfu x4 4; have hf5 := hfu x5 5
    rw [hc_eq]
    change |(x * x) * P - (aaSVal (aaSAdd (aaTrunc56 (aaSMul xc xc)) (.pos (Nat.shiftRight (Nat.mul
      rlin rlin) 57))) +
        aaSVal (aaMul2Trunc56 xc x0) * u 0 + aaSVal (aaMul2Trunc56 xc x1) * u 1 +
        aaSVal (aaMul2Trunc56 xc x2) * u 2 + aaSVal (aaMul2Trunc56 xc x3) * u 3 +
        aaSVal (aaMul2Trunc56 xc x4) * u 4 + aaSVal (aaMul2Trunc56 xc x5) * u 5)| ≤
      ((Nat.add 8 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs xc)) xe)
        (Nat.add (Nat.mul (Nat.mul 2 rlin) xe) (Nat.mul xe xe))))
        (aaCeilShift56 (Nat.shiftRight (Nat.mul rlin rlin) 1))) : Nat) : ℝ)
    rw [show ((Nat.add 8 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs xc)) xe)
          (Nat.add (Nat.mul (Nat.mul 2 rlin) xe) (Nat.mul xe xe))))
        (aaCeilShift56 (Nat.shiftRight (Nat.mul rlin rlin) 1))) : Nat) : ℝ) =
      8 + (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs xc)) xe)
        (Nat.add (Nat.mul (Nat.mul 2 rlin) xe) (Nat.mul xe xe))) : ℝ) +
        (aaCeilShift56 (Nat.shiftRight (Nat.mul rlin rlin) 1) : ℝ) by
      change ((8 + (_ + _) : Nat) : ℝ) = _; push_cast; ring]
    rw [show (x * x) * P - (aaSVal (aaSAdd (aaTrunc56 (aaSMul xc xc)) (.pos (Nat.shiftRight (Nat.mul
      rlin rlin) 57))) +
        aaSVal (aaMul2Trunc56 xc x0) * u 0 + aaSVal (aaMul2Trunc56 xc x1) * u 1 +
        aaSVal (aaMul2Trunc56 xc x2) * u 2 + aaSVal (aaMul2Trunc56 xc x3) * u 3 +
        aaSVal (aaMul2Trunc56 xc x4) * u 4 + aaSVal (aaMul2Trunc56 xc x5) * u 5) =
        ((x * x) * P - (aaSVal (aaSAdd (aaTrunc56 (aaSMul xc xc)) (.pos (Nat.shiftRight (Nat.mul
          rlin rlin) 57))) +
          (2 * aaSVal xc * L) / P)) +
        ((2 * aaSVal xc * aaSVal x0) / P * u 0 - aaSVal (aaMul2Trunc56 xc x0) * u 0) +
        ((2 * aaSVal xc * aaSVal x1) / P * u 1 - aaSVal (aaMul2Trunc56 xc x1) * u 1) +
        ((2 * aaSVal xc * aaSVal x2) / P * u 2 - aaSVal (aaMul2Trunc56 xc x2) * u 2) +
        ((2 * aaSVal xc * aaSVal x3) / P * u 3 - aaSVal (aaMul2Trunc56 xc x3) * u 3) +
        ((2 * aaSVal xc * aaSVal x4) / P * u 4 - aaSVal (aaMul2Trunc56 xc x4) * u 4) +
        ((2 * aaSVal xc * aaSVal x5) / P * u 5 - aaSVal (aaMul2Trunc56 xc x5) * u 5) by
      dsimp only [L, aaLin]; ring]
    rw [abs_le] at hbase hf0 hf1 hf2 hf3 hf4 hf5 ⊢; constructor <;> linarith

theorem aaMem_delta_partials {b : CBox6} {x : Fin 6 → ℝ}
    (hx : (tBox b).mem x) :
    let u := boxU b x
    let X (i : Fin 6) := aaSqrVar i.val (b.lo i) (b.hi i)
    let X0 := X 0
    let X1 := X 1
    let X2 := X 2
    let X3 := X 3
    let X4 := X 4
    let X5 := X 5
    let S := aaAdd (aaAdd (aaAdd X0 X1) X2) (aaAdd (aaAdd X3 X4) X5)
    aaMem u (aaAdd (aaMul (aaSub X5 X4) (aaSub X2 X1))
      (aaMul X3 (aaSub (aaSub S (aaScale2 X3)) (aaScale3 X0))))
      (dXPartY 0 x) ∧
    aaMem u (aaAdd (aaMul (aaSub X3 X5) (aaSub X0 X2))
      (aaMul X4 (aaSub (aaSub S (aaScale2 X4)) (aaScale3 X1))))
      (dXPartY 1 x) ∧
    aaMem u (aaAdd (aaMul (aaSub X3 X4) (aaSub X0 X1))
      (aaMul X5 (aaSub (aaSub S (aaScale2 X5)) (aaScale3 X2))))
      (dXPartY 2 x) ∧
    aaMem u (aaAdd (aaMul (aaSub X4 X2) (aaSub X1 X5))
      (aaMul X0 (aaSub (aaSub S (aaScale2 X0)) (aaScale3 X3))))
      (dXPartY 3 x) ∧
    aaMem u (aaAdd (aaMul (aaSub X5 X0) (aaSub X2 X3))
      (aaMul X1 (aaSub (aaSub S (aaScale2 X1)) (aaScale3 X4))))
      (deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) ∧
    aaMem u (aaAdd (aaMul (aaSub X3 X1) (aaSub X0 X4))
      (aaMul X2 (aaSub (aaSub S (aaScale2 X2)) (aaScale3 X5))))
      (dXPartY 5 x) := by
  dsimp only
  have hu i : |boxU b x i| ≤ 1 := (boxU_spec hx i).1
  have hx0 := aaMem_sqrVar hx 0
  have hx1 := aaMem_sqrVar hx 1
  have hx2 := aaMem_sqrVar hx 2
  have hx3 := aaMem_sqrVar hx 3
  have hx4 := aaMem_sqrVar hx 4
  have hx5 := aaMem_sqrVar hx 5
  have ht25 := aaMem_add hx0 hx1
  have hS := aaMem_add (aaMem_add ht25 hx2) (aaMem_add (aaMem_add hx3 hx4) hx5)
  have hdX0 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx4) (aaMem_sub hx2 hx1))
    (aaMem_mul hu hx3 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx3)) (aaMem_scale3 hx0)))
  rw [show (x 5 * x 5 - x 4 * x 4) * (x 2 * x 2 - x 1 * x 1) +
      x 3 * x 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 3 * x 3) - 3 * (x 0 * x 0)) = dXPartY 0 x by
      simp only [dXPartY]; unfold g4dDX1; ring] at hdX0
  have hdX1 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx5) (aaMem_sub hx0 hx2))
    (aaMem_mul hu hx4 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx4)) (aaMem_scale3 hx1)))
  rw [show (x 3 * x 3 - x 5 * x 5) * (x 0 * x 0 - x 2 * x 2) +
      x 4 * x 4 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 4 * x 4) - 3 * (x 1 * x 1)) = dXPartY 1 x by
      simp only [dXPartY]; unfold g4dDX2; ring] at hdX1
  have hdX2 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx4) (aaMem_sub hx0 hx1))
    (aaMem_mul hu hx5 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx5)) (aaMem_scale3 hx2)))
  rw [show (x 3 * x 3 - x 4 * x 4) * (x 0 * x 0 - x 1 * x 1) +
      x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 5 * x 5) - 3 * (x 2 * x 2)) = dXPartY 2 x by
      simp only [dXPartY]; unfold g4dDX3; ring] at hdX2
  have hdX3 := aaMem_add (aaMem_mul hu (aaMem_sub hx4 hx2) (aaMem_sub hx1 hx5))
    (aaMem_mul hu hx0 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx0)) (aaMem_scale3 hx3)))
  rw [show (x 4 * x 4 - x 2 * x 2) * (x 1 * x 1 - x 5 * x 5) +
      x 0 * x 0 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 0 * x 0) - 3 * (x 3 * x 3)) = dXPartY 3 x by
      simp only [dXPartY]; unfold deltaX4; ring] at hdX3
  have hdX4 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx0) (aaMem_sub hx2 hx3))
    (aaMem_mul hu hx1 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx1)) (aaMem_scale3 hx4)))
  rw [show (x 5 * x 5 - x 0 * x 0) * (x 2 * x 2 - x 3 * x 3) +
      x 1 * x 1 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 1 * x 1) - 3 * (x 4 * x 4)) = deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4)
          (x 5 * x 5) (x 3 * x 3) by
      unfold deltaX4; ring] at hdX4
  have hdX5 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx1) (aaMem_sub hx0 hx4))
    (aaMem_mul hu hx2 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx2)) (aaMem_scale3 hx5)))
  rw [show (x 3 * x 3 - x 1 * x 1) * (x 0 * x 0 - x 4 * x 4) +
      x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 2 * x 2) - 3 * (x 5 * x 5)) = dXPartY 5 x by
      simp only [dXPartY]; unfold g4dDX6; ring] at hdX5
  exact ⟨hdX0, hdX1, hdX2, hdX3, hdX4, hdX5⟩

/-- Enclose the squared-edge upsilon polynomial through its factored Heron formula. -/
theorem aaMem_upsX_heron {u : Fin 6 → ℝ} (hu : ∀ i, |u i| ≤ 1)
    {A B C : AA6} {a b c : ℝ}
    (ha : aaMem u A a) (hb : aaMem u B b) (hc : aaMem u C c) :
    aaMem u
      (aaMul (aaMul (aaAdd (aaAdd A B) C) (aaSub (aaAdd A B) C))
        (aaMul (aaSub (aaAdd A C) B) (aaSub (aaAdd B C) A)))
      (upsX (a * a) (b * b) (c * c)) := by
  rw [← upsX_sq_heron]
  have hab := aaMem_add ha hb
  exact aaMem_mul hu (aaMem_mul hu (aaMem_add hab hc) (aaMem_sub hab hc))
    (aaMem_mul hu (aaMem_sub (aaMem_add ha hc) hb) (aaMem_sub (aaMem_add hb hc) ha))

theorem aaMem_invPos_const {u : Fin 6 → ℝ} {c : AASN} {e : Nat}
    {U : AA6} {v : ℝ} (hok : aaInvPos (.const c e) = some U)
    (hv : aaMem u (.const c e) v) : 0 < v ∧ aaMem u U v⁻¹ := by
  set P : ℝ := (aaPS56 : ℝ)
  have hP : 0 < P := aaPS56_pos_R
  have hPne : P ≠ 0 := aaPS56_ne_R
  simp only [aaInvPos] at hok
  cases hsub : aaSubPosOpt c e with
  | none => rw [hsub] at hok; cases hok
  | some l =>
    rw [hsub] at hok; injection hok with hU; subst hU
    obtain ⟨hl_pos, hc_eq⟩ := aaSubPosOpt_spec hsub
    set h := Nat.add l (Nat.add e e)
    have hh_eq : (h : ℝ) = aaSVal c + (e : ℝ) := by
      dsimp only [h]; simp only [natAdd_eq, Nat.cast_add]; rw [hc_eq]; push_cast; ring
    have hl_eq : (l : ℝ) = aaSVal c - (e : ℝ) := by rw [hc_eq]; push_cast; ring
    rw [aaMem_const_iff, abs_le] at hv
    have htlo : (l : ℝ) ≤ v * P := by linarith
    have hthi : v * P ≤ (h : ℝ) := by linarith
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
    have hvpos : 0 < v := (mul_pos_iff_of_pos_right hP).mp (lt_of_lt_of_le hlR htlo)
    have hh_pos : 0 < h := by dsimp only [h]; change 0 < l + (e + e); omega
    set lo := Nat.div aaPSSq56 h; set hi := aaCeilDiv aaPSSq56 l
    have hlo_le : (lo : ℝ) ≤ v⁻¹ * P := by
      have h1 := nat_div_le_R aaPSSq56 h hh_pos
      have h2 : (aaPSSq56 : ℝ) / (h : ℝ) ≤ (aaPSSq56 : ℝ) / (v * P) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hvpos hP) hthi
      rw [show (aaPSSq56 : ℝ) / (v * P) = v⁻¹ * P by
        dsimp [P]
        rw [aaPSSq56_R]
        field_simp [ne_of_gt hvpos, hPne]] at h2
      exact le_trans h1 h2
    have hhi_ge : v⁻¹ * P ≤ (hi : ℝ) := by
      have h1 := aaCeilDiv_ge aaPSSq56 l hl_pos
      have h2 : (aaPSSq56 : ℝ) / (v * P) ≤ (aaPSSq56 : ℝ) / (l : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlR htlo
      rw [show (aaPSSq56 : ℝ) / (v * P) = v⁻¹ * P by
        dsimp [P]
        rw [aaPSSq56_R]
        field_simp [ne_of_gt hvpos, hPne]] at h2
      exact le_trans h2 h1
    have hlohi : lo ≤ hi := Nat.cast_le (α := ℝ).mp (le_trans hlo_le hhi_ge)
    set mid := Nat.shiftRight (Nat.add lo hi) 1
    have hmid_eq : mid = (lo + hi) / 2 := by dsimp [mid]; rw [Nat.shiftRight_eq_div_pow]
    have hmid_le : mid ≤ hi := by rw [hmid_eq]; omega
    have hmid_sub : (mid : ℝ) - (lo : ℝ) ≤ (hi : ℝ) - (mid : ℝ) := by
      have : 2 * (mid : ℝ) ≤ (lo : ℝ) + (hi : ℝ) := by exact_mod_cast (show 2 * mid ≤ lo + hi by
        rw [hmid_eq]; omega)
      linarith
    refine ⟨hvpos, ?_⟩; rw [aaMem_const_iff, aaSVal_pos]
    change |v⁻¹ * P - (mid : ℝ)| ≤ ((hi - mid : Nat) : ℝ)
    rw [Nat.cast_sub hmid_le, abs_le]; constructor <;> linarith

theorem aaMem_invPos {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X U : AA6} {v : ℝ} (hok : aaInvPos X = some U) (hv : aaMem u X v) :
    0 < v ∧ aaMem u U v⁻¹ := by
  set P : ℝ := (aaPS56 : ℝ); have hP : 0 < P := aaPS56_pos_R; have hPne : P ≠ 0 := aaPS56_ne_R
  cases X with
  | const c e => exact aaMem_invPos_const hok hv
  | aff c a0 a1 a2 a3 a4 a5 e =>
    simp only [aaInvPos] at hok
    set rad : Nat := Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)
    change Option.casesOn (aaSubPosOpt c rad) none _ = some U at hok
    cases hsub : aaSubPosOpt c rad with
    | none => rw [hsub] at hok; cases hok
    | some l =>
      rw [hsub] at hok; injection hok with hU; subst hU
      obtain ⟨hl_pos, hc_eq⟩ := aaSubPosOpt_spec hsub
      set h := Nat.add l (Nat.add rad rad)
      have hh_eq : (h : ℝ) = aaSVal c + (rad : ℝ) := by
        dsimp only [h]; simp only [natAdd_eq, Nat.cast_add]; rw [hc_eq]; push_cast; ring
      have hl_eq : (l : ℝ) = aaSVal c - (rad : ℝ) := by rw [hc_eq]; push_cast; ring
      have ⟨htlo', hthi'⟩ := aaMem_interval hu hv
      have htlo : (l : ℝ) ≤ v * P := by linarith
      have hthi : v * P ≤ (h : ℝ) := by linarith
      set t : ℝ := v * P
      have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
      have ht_pos : 0 < t := lt_of_lt_of_le hlR htlo
      have hvpos : 0 < v := (mul_pos_iff_of_pos_right hP).mp ht_pos
      have hlh_nat : l ≤ h := Nat.cast_le (α := ℝ).mp (le_trans htlo hthi)
      have hh_pos : 0 < h := lt_of_lt_of_le hl_pos hlh_nat
      have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
      set lh : Nat := Nat.add l h
      have hlh_pos : 0 < lh := by dsimp [lh]; omega
      have hlh2_pos : 0 < Nat.mul lh lh := Nat.mul_pos hlh_pos hlh_pos
      set aNeg : Nat := aaCeilDiv aaFourPCube56 (Nat.mul lh lh)
      set aNegR : ℝ := (aNeg : ℝ)
      have hs_ge : 4 / ((lh : ℝ) * (lh : ℝ)) ≤ aNegR / (P * P * P) := by
        have h1 := aaCeilDiv_ge aaFourPCube56 (Nat.mul lh lh) hlh2_pos
        rw [aaFourPCube56_R, show ((Nat.mul lh lh : Nat) : ℝ) = (lh : ℝ) * (lh : ℝ) by simp] at h1
        have hP3 : 0 < P * P * P := by positivity
        have hlh2 : 0 < (lh : ℝ) * (lh : ℝ) := by positivity
        rw [div_le_div_iff₀ hlh2 hP3]
        linarith [(div_le_iff₀ hlh2).mp h1]
      set g : ℝ → ℝ := fun z => (P * P) / z + (aNegR / P) * z
      have hg_lo : 4 * (P * P) / (lh : ℝ) ≤ g t := by
        have hlhR : (0 : ℝ) < (lh : ℝ) := by exact_mod_cast hlh_pos
        have hid : (P * P) / t + (4 * (P * P) / ((lh : ℝ) * (lh : ℝ))) * t - 4 * (P * P) / (lh : ℝ)
          =
            (P * P) * (2 * t - (lh : ℝ)) ^ 2 / (t * ((lh : ℝ) * (lh : ℝ))) := by
          field_simp [ne_of_gt ht_pos, ne_of_gt hlhR]; ring
        have h1 : 4 * (P * P) / (lh : ℝ) ≤ (P * P) / t + (4 * (P * P) / ((lh : ℝ) * (lh : ℝ))) * t
          := by
          linarith [show 0 ≤ (P * P) * (2 * t - (lh : ℝ)) ^ 2 / (t * ((lh : ℝ) * (lh : ℝ))) by
            positivity]
        have h2 : (4 * (P * P) / ((lh : ℝ) * (lh : ℝ))) * t ≤ (aNegR / P) * t := by
          have hmul := mul_le_mul_of_nonneg_right hs_ge (show 0 ≤ P * P by positivity)
          rw [show aNegR / (P * P * P) * (P * P) = aNegR / P by field_simp [hPne],
              show 4 / ((lh : ℝ) * (lh : ℝ)) * (P * P) = 4 * (P * P) / ((lh : ℝ) * (lh : ℝ)) by
                ring] at hmul
          exact mul_le_mul_of_nonneg_right hmul (le_of_lt ht_pos)
        dsimp only [g]; linarith
      have hg_hi : g t ≤ max (g (l : ℝ)) (g (h : ℝ)) := by
        rcases eq_or_lt_of_le (show (l : ℝ) ≤ (h : ℝ) by exact_mod_cast hlh_nat) with heq | hlt
        · rw [show t = (l : ℝ) from le_antisymm (heq ▸ hthi) htlo]; exact le_max_left _ _
        · have hconv : ((h : ℝ) - t) * g (l : ℝ) + (t - (l : ℝ)) * g (h : ℝ) - ((h : ℝ) - (l : ℝ)) *
          g t =
              (P * P) * ((h : ℝ) - t) * (t - (l : ℝ)) * ((h : ℝ) - (l : ℝ)) / ((l : ℝ) * (h : ℝ) *
                t) := by
            dsimp only [g]; field_simp [ne_of_gt hlR, ne_of_gt hhR, ne_of_gt ht_pos]; ring
          have hnn : 0 ≤ (P * P) * ((h : ℝ) - t) * (t - (l : ℝ)) * ((h : ℝ) - (l : ℝ)) / ((l : ℝ) *
            (h : ℝ) * t) := by
            have : 0 ≤ (h : ℝ) - t := by linarith
            have : 0 ≤ t - (l : ℝ) := by linarith
            have : 0 ≤ (h : ℝ) - (l : ℝ) := by linarith
            positivity
          have hlin_le : ((h : ℝ) - t) * g (l : ℝ) + (t - (l : ℝ)) * g (h : ℝ) ≤
              ((h : ℝ) - (l : ℝ)) * max (g (l : ℝ)) (g (h : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left (le_max_left (g (l : ℝ)) (g (h : ℝ))) (show 0 ≤ (h :
              ℝ) - t by linarith),
                      mul_le_mul_of_nonneg_left (le_max_right (g (l : ℝ)) (g (h : ℝ))) (show 0 ≤ t -
                        (l : ℝ) by linarith)]
          exact le_of_mul_le_mul_left (by linarith : ((h : ℝ) - (l : ℝ)) * g t ≤ ((h : ℝ) - (l : ℝ))
            * max (g (l : ℝ)) (g (h : ℝ))) (by linarith)
      set gLo : Nat := Nat.div aaFourPSSq56 lh
      set glHi : Nat := Nat.add (aaCeilDiv aaPSSq56 l) (aaCeilShift56 (Nat.mul aNeg l))
      set ghHi : Nat := Nat.add (aaCeilDiv aaPSSq56 h) (aaCeilShift56 (Nat.mul aNeg h))
      set gHi : Nat := Bool.casesOn (Nat.ble glHi ghHi) glHi ghHi
      have hgLo_le : (gLo : ℝ) ≤ g t := by
        have h1 := nat_div_le_R aaFourPSSq56 lh hlh_pos
        rw [aaFourPSSq56_R] at h1; exact le_trans h1 hg_lo
      have hgp_le : ∀ (z : Nat), 0 < z → g (z : ℝ) ≤ ((Nat.add (aaCeilDiv aaPSSq56 z) (aaCeilShift56
        (Nat.mul aNeg z)) : Nat) : ℝ) :=
        fun z hz => by
          have h1 := aaCeilDiv_ge aaPSSq56 z hz
          rw [aaPSSq56_R] at h1
          have h2 := aaCeilShift56_ge (Nat.mul aNeg z)
          rw [show ((Nat.mul aNeg z : Nat) : ℝ) / (aaPS56 : ℝ) = (aNegR / P) * (z : ℝ) by
            simp only [natMul_eq, Nat.cast_mul, aNegR, P]; ring] at h2
          dsimp only [g]; simp only [natAdd_eq, Nat.cast_add]; linarith
      have hgHi_ge : max (g (l : ℝ)) (g (h : ℝ)) ≤ (gHi : ℝ) := by
        dsimp only [gHi]
        cases hble : Nat.ble glHi ghHi
        · have hnot : ¬ glHi ≤ ghHi := fun hle => by rw [Nat.ble_eq.mpr hle] at hble; cases hble
          exact max_le (hgp_le l hl_pos) (le_trans (hgp_le h hh_pos) (by exact_mod_cast (show ghHi ≤
            glHi by omega)))
        · exact max_le (le_trans (hgp_le l hl_pos) (by exact_mod_cast (Nat.ble_eq.mp hble))) (hgp_le
          h hh_pos)
      have hg_bounds : (gLo : ℝ) ≤ g t ∧ g t ≤ (gHi : ℝ) := ⟨hgLo_le, le_trans hg_hi hgHi_ge⟩
      set mid : Nat := Nat.shiftRight (Nat.add gLo gHi) 1
      have hmid_eq : mid = (gLo + gHi) / 2 := by dsimp [mid]; rw [Nat.shiftRight_eq_div_pow]
      have hmid_le : mid ≤ gHi := by
        have := Nat.cast_le (α := ℝ).mp (le_trans hg_bounds.1 hg_bounds.2); rw [hmid_eq]; omega
      have hmid_sub : (mid : ℝ) - (gLo : ℝ) ≤ (gHi : ℝ) - (mid : ℝ) := by
        have : 2 * (mid : ℝ) ≤ (gLo : ℝ) + (gHi : ℝ) := by exact_mod_cast (show 2 * mid ≤ gLo + gHi
          by rw [hmid_eq]; omega)
        linarith
      have hg_mid : |g t - (mid : ℝ)| ≤ ((Nat.sub gHi mid : Nat) : ℝ) := by
        change |g t - (mid : ℝ)| ≤ ((gHi - mid : Nat) : ℝ)
        rw [Nat.cast_sub hmid_le, abs_le]; constructor <;> linarith
      rw [aaMem_aff_iff] at hv
      have hv' : |t - (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5)| ≤ (e : ℝ) := by
        dsimp [t, P, aaLin]
        convert hv using 2
        ring
      set eps : ℝ := t - (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5)
      have hinv_eq : v⁻¹ * P = g t + (-(aNegR)) / P * (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5 + eps)
        := by
        rw [show aaSVal c + aaLin u a0 a1 a2 a3 a4 a5 + eps = t by dsimp [eps]; ring]
        dsimp only [g, t]; field_simp [ne_of_gt hvpos, hPne]; ring
      have herr_a : ∀ (k : AASN) (i : Fin 6),
          |(-aNegR * aaSVal k) / P * u i - aaSVal (aaMulNegNatTrunc56 aNeg k) * u i| ≤ 1 := fun k i
            => by
        rw [show (-aNegR * aaSVal k) / P * u i - aaSVal (aaMulNegNatTrunc56 aNeg k) * u i =
            ((-aNegR * aaSVal k) / P - aaSVal (aaMulNegNatTrunc56 aNeg k)) * u i by ring, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (aaMulNegNatTrunc56_err aNeg k) (abs_nonneg _))
          (by linarith [hu i])
      have hfc := aaMulNegNatTrunc56_err aNeg c
      have hf0 := herr_a a0 0; have hf1 := herr_a a1 1; have hf2 := herr_a a2 2
      have hf3 := herr_a a3 3; have hf4 := herr_a a4 4; have hf5 := herr_a a5 5
      have heps_err : |(-aNegR) / P * eps| ≤ (aaCeilShift56 (Nat.mul aNeg e) : ℝ) := by
        rw [show (-aNegR) / P * eps = (-(aNegR * eps)) / P by ring,
            abs_div, abs_neg, abs_mul, abs_of_pos hP, abs_of_nonneg (Nat.cast_nonneg aNeg)]
        have h1 : aNegR * |eps| ≤ ((Nat.mul aNeg e : Nat) : ℝ) := by
          simp only [natMul_eq, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg
            aNeg)
        exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hP)) (aaCeilShift56_ge _)
      refine ⟨hvpos, ?_⟩
      rw [aaMem_aff_iff]
      change |v⁻¹ * P - (aaSVal (aaSAdd (.pos mid) (aaMulNegNatTrunc56 aNeg c)) +
        aaSVal (aaMulNegNatTrunc56 aNeg a0) * u 0 + aaSVal (aaMulNegNatTrunc56 aNeg a1) * u 1 +
        aaSVal (aaMulNegNatTrunc56 aNeg a2) * u 2 + aaSVal (aaMulNegNatTrunc56 aNeg a3) * u 3 +
        aaSVal (aaMulNegNatTrunc56 aNeg a4) * u 4 + aaSVal (aaMulNegNatTrunc56 aNeg a5) * u 5)| ≤ _
      have hres : |v⁻¹ * P - (aaSVal (aaSAdd (.pos mid) (aaMulNegNatTrunc56 aNeg c)) +
        aaSVal (aaMulNegNatTrunc56 aNeg a0) * u 0 + aaSVal (aaMulNegNatTrunc56 aNeg a1) * u 1 +
        aaSVal (aaMulNegNatTrunc56 aNeg a2) * u 2 + aaSVal (aaMulNegNatTrunc56 aNeg a3) * u 3 +
        aaSVal (aaMulNegNatTrunc56 aNeg a4) * u 4 + aaSVal (aaMulNegNatTrunc56 aNeg a5) * u 5)| ≤
        ((Nat.sub gHi mid : Nat) : ℝ) + 7 + (aaCeilShift56 (Nat.mul aNeg e) : ℝ) := by
        rw [show v⁻¹ * P - (aaSVal (aaSAdd (.pos mid) (aaMulNegNatTrunc56 aNeg c)) +
          aaSVal (aaMulNegNatTrunc56 aNeg a0) * u 0 + aaSVal (aaMulNegNatTrunc56 aNeg a1) * u 1 +
          aaSVal (aaMulNegNatTrunc56 aNeg a2) * u 2 + aaSVal (aaMulNegNatTrunc56 aNeg a3) * u 3 +
          aaSVal (aaMulNegNatTrunc56 aNeg a4) * u 4 + aaSVal (aaMulNegNatTrunc56 aNeg a5) * u 5) =
          (g t - (mid : ℝ)) +
          ((-aNegR * aaSVal c) / P - aaSVal (aaMulNegNatTrunc56 aNeg c)) +
          ((-aNegR * aaSVal a0) / P * u 0 - aaSVal (aaMulNegNatTrunc56 aNeg a0) * u 0) +
          ((-aNegR * aaSVal a1) / P * u 1 - aaSVal (aaMulNegNatTrunc56 aNeg a1) * u 1) +
          ((-aNegR * aaSVal a2) / P * u 2 - aaSVal (aaMulNegNatTrunc56 aNeg a2) * u 2) +
          ((-aNegR * aaSVal a3) / P * u 3 - aaSVal (aaMulNegNatTrunc56 aNeg a3) * u 3) +
          ((-aNegR * aaSVal a4) / P * u 4 - aaSVal (aaMulNegNatTrunc56 aNeg a4) * u 4) +
          ((-aNegR * aaSVal a5) / P * u 5 - aaSVal (aaMulNegNatTrunc56 aNeg a5) * u 5) +
          (-aNegR) / P * eps by rw [hinv_eq, aaSVal_sAdd, aaSVal_pos]; dsimp only [aaLin]; ring]
        rw [abs_le] at hg_mid hfc hf0 hf1 hf2 hf3 hf4 hf5 heps_err ⊢
        constructor <;> linarith
      refine le_trans hres (le_of_eq ?_)
      change ((Nat.sub gHi mid : Nat) : ℝ) + 7 + (aaCeilShift56 (Nat.mul aNeg e) : ℝ) =
        (((Nat.sub gHi mid + 7) + aaCeilShift56 (Nat.mul aNeg e) : Nat) : ℝ)
      push_cast; rfl

/-! ## 5. Algebraic Equivalence & Full `WingAA1Core` Soundness -/

private theorem oxD2WingTarget_eq_simp (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (h1 : cfg.lmMask 1 = true) (h2 : cfg.lmMask 2 = true)
    (h4 : cfg.lmMask 4 = true) (h5 : cfg.lmMask 5 = true) :
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let negG : ℝ := -gR
    let ng0 : ℝ := gchi0R * negG
    let dc1 : ℝ := gchi1R * negG
    let twoDc1 : ℝ := dc1 + dc1
    let cm : ℝ := (4 * mm1 / Real.pi) * negG
    let cB : ℝ := (qrVal cfg.cB : ℝ)
    let ng0B : ℝ := ng0 + cB
    let cmB : ℝ := cm + cB
    let cVol : ℝ := gR / 12
    let x0 := x 0 * x 0; let x1 := x 1 * x 1; let x2 := x 2 * x 2
    let x3 := x 3 * x 3; let x4 := x 4 * x 4; let x5 := x 5 * x 5
    let S := x0 + x1 + x2 + (x3 + x4 + x5)
    let t18 := x1 + x2 - x3; let t22 := x0 + x2 - x4; let t26 := x0 + x1 - x5
    let D := (4 * x0) * (x1 * x2) - x0 * (t18 * t18) - x1 * (t22 * t22) - x2 * (t26 * t26) + (t18 *
      t22) * t26
    let dX0 := (x5 - x4) * (x2 - x1) + x3 * (S - 2 * x3 - 3 * x0)
    let dX1 := (x3 - x5) * (x0 - x2) + x4 * (S - 2 * x4 - 3 * x1)
    let dX2 := (x3 - x4) * (x0 - x1) + x5 * (S - 2 * x5 - 3 * x2)
    let dX3 := (x4 - x2) * (x1 - x5) + x0 * (S - 2 * x0 - 3 * x3)
    let dX5 := (x3 - x1) * (x0 - x4) + x2 * (S - 2 * x2 - 3 * x5)
    let Ua := (x 1 + x 0 + x 5) * (x 1 + x 0 - x 5) * ((x 1 + x 5 - x 0) * (x 0 + x 5 - x 1))
    let Ub := (x 1 + x 2 + x 3) * (x 1 + x 2 - x 3) * ((x 1 + x 3 - x 2) * (x 2 + x 3 - x 1))
    let c1 := ng0 + x 1 * dc1
    let cm2_0 := if cfg.lmMask 0 then ng0B - x 0 * dc1 else cmB - x 0 * twoDc1
    let cd0 := if cfg.lmMask 0 then ng0 * (x 1 - x 0) + cB * x 1 else cmB * x 1 - c1 * x 0
    let cm2_2 := ng0 - x 2 * dc1; let cd2 := ng0 * (x 1 - x 2)
    let cm2_3 := if cfg.lmMask 3 then ng0 - x 3 * dc1 else cm - x 3 * twoDc1
    let cd3 := if cfg.lmMask 3 then ng0 * (x 1 - x 3) else cm * x 1 - c1 * x 3
    let cm2_4 := ng0 - x 4 * dc1; let cd4 := ng0 * (x 1 - x 4)
    let cm2_5 := ng0 - x 5 * dc1; let cd5 := ng0 * (x 1 - x 5)
    let termA := (cd0 * x 0 * dX2 + cd5 * x 5 * dX3) * Ua⁻¹
    let termB := (cd2 * x 2 * dX0 + cd3 * x 3 * dX5) * Ub⁻¹
    let alg1 := x 1 * dX1 * cVol + 2 * (cd4 * x 4 - termA - termB)
    let twoY1 := 2 * x 1
    let ddX0 := twoY1 * (x3 + x4 - x5); let ddX1 := -4 * (x 1 * x4)
    let ddX2 := twoY1 * (x5 + x4 - x3); let ddX3 := twoY1 * (x0 + x4 - x2); let ddX5 := twoY1 * (x2
      + x4 - x0)
    let fourY1 := 4 * x 1
    let dUa := fourY1 * (x0 + x5 - x1); let dUb := fourY1 * (x2 + x3 - x1)
    let mDnA := x 0 * (cm2_0 * dX2 + cd0 * ddX2) + x 5 * (cm2_5 * dX3 + cd5 * ddX3)
    let mDnB := x 2 * (cm2_2 * dX0 + cd2 * ddX0) + x 3 * (cm2_3 * dX5 + cd3 * ddX5)
    let mAlg1 := (dX1 + x 1 * ddX1) * cVol + 2 * (cm2_4 * x 4 - (mDnA - termA * dUa) * Ua⁻¹ - (mDnB
      - termB * dUb) * Ub⁻¹)
    oxD2WingTarget cfg x = alg1 * (x 1 * dX1 * D⁻¹) - mAlg1 := by
  dsimp only
  have hD : (4 * (x 0 * x 0)) * (x 1 * x 1 * (x 2 * x 2)) - x 0 * x 0 * ((x 1 * x 1 + x 2 * x 2 - x
    3 * x 3) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
      x 1 * x 1 * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) -
      x 2 * x 2 * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) +
      (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 1 *
        x 1 - x 5 * x 5) = deltaXY x := by
    unfold deltaXY deltaX; ring
  have hd0 : (x 5 * x 5 - x 4 * x 4) * (x 2 * x 2 - x 1 * x 1) +
      x 3 * x 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - 2 * (x
        3 * x 3) - 3 * (x 0 * x 0)) = dXPartY 0 x := by
    simp only [dXPartY]; unfold g4dDX1; ring
  have hd1 : (x 3 * x 3 - x 5 * x 5) * (x 0 * x 0 - x 2 * x 2) +
      x 4 * x 4 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - 2 * (x
        4 * x 4) - 3 * (x 1 * x 1)) = dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX2; ring
  have hd2 : (x 3 * x 3 - x 4 * x 4) * (x 0 * x 0 - x 1 * x 1) +
      x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - 2 * (x
        5 * x 5) - 3 * (x 2 * x 2)) = dXPartY 2 x := by
    simp only [dXPartY]; unfold g4dDX3; ring
  have hd3 : (x 4 * x 4 - x 2 * x 2) * (x 1 * x 1 - x 5 * x 5) +
      x 0 * x 0 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - 2 * (x
        0 * x 0) - 3 * (x 3 * x 3)) = dXPartY 3 x := by
    simp only [dXPartY]; unfold deltaX4; ring
  have hd5 : (x 3 * x 3 - x 1 * x 1) * (x 0 * x 0 - x 4 * x 4) +
      x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - 2 * (x
        2 * x 2) - 3 * (x 5 * x 5)) = dXPartY 5 x := by
    simp only [dXPartY]; unfold g4dDX6; ring
  have hUa := upsX_sq_heron (x 1) (x 0) (x 5)
  have hUb := upsX_sq_heron (x 1) (x 2) (x 3)
  rw [hD, hd0, hd1, hd2, hd3, hd5, hUa, hUb]
  unfold oxD2WingTarget oxDerivAlg2 oxDerivCoef
  simp only [h1, h2, h4, h5, show (1:Fin 6) ≠ 0 by decide, show (2:Fin 6) ≠ 0 by decide,
    show (3:Fin 6) ≠ 0 by decide, show (4:Fin 6) ≠ 0 by decide, show (5:Fin 6) ≠ 0 by decide,
      ↓reduceIte]
  cases cfg.lmMask 0 <;> cases cfg.lmMask 3 <;> cases cfg.gHalf <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem packWingAA1Cfg_sound (u : Fin 6 → ℝ) (hu : ∀ i : Fin 6, |u i| ≤ 1)
    (cfg : OxDebtCfg) (hok : (packWingAA1Cfg cfg).lmWingsOk = true) :
    let p := packWingAA1Cfg cfg
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let negG : ℝ := -gR
    cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true ∧
    p.lm0 = cfg.lmMask 0 ∧ p.lm3 = cfg.lmMask 3 ∧
    aaMem u p.ng0 (gchi0R * negG) ∧
    aaMem u p.dc1 (gchi1R * negG) ∧
    aaMem u p.twoDc1 (gchi1R * negG + gchi1R * negG) ∧
    aaMem u p.cm ((4 * mm1 / Real.pi) * negG) ∧
    aaMem u p.cB (qrVal cfg.cB : ℝ) ∧
    aaMem u p.ng0B (gchi0R * negG + (qrVal cfg.cB : ℝ)) ∧
    aaMem u p.cmB ((4 * mm1 / Real.pi) * negG + (qrVal cfg.cB : ℝ)) ∧
    aaMem u p.cVol (gR / 12) := by
  dsimp only [packWingAA1Cfg] at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hnegG : aaMem u (Bool.casesOn cfg.gHalf aaNegOne aaNegHalf) (-(if cfg.gHalf then (1:ℝ)/2 else
    1)) := by
    cases cfg.gHalf
    · simpa using aaMem_negOne u
    · simpa using aaMem_negHalf u
  have hng0 := aaMem_mul hu (aaMem_Gchi0 u) hnegG
  have hdc1 := aaMem_mul hu (aaMem_Gchi1 u) hnegG
  have hcm := aaMem_mul hu (aaMem_4Mm1Pi u) hnegG
  have hcB := aaMem_packQR u cfg.cB
  have hcVol : aaMem u (aaPackQR (Bool.casesOn cfg.gHalf ⟨1, 11⟩ ⟨1, 23⟩))
      ((if cfg.gHalf then (1:ℝ)/2 else 1) / 12) := by
    cases cfg.gHalf
    · convert aaMem_packQR u ⟨1, 11⟩ using 1; norm_num [qrVal]
    · convert aaMem_packQR u ⟨1, 23⟩ using 1; norm_num [qrVal]
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2, rfl, rfl, hng0, hdc1, aaMem_add hdc1 hdc1, hcm, hcB,
    aaMem_add hng0 hcB, aaMem_add hcm hcB, hcVol⟩

private theorem evalD2WingAA1_sound (cfg : OxDebtCfg) (b : CBox6) (r : AA6)
    (hlm : (packWingAA1Cfg cfg).lmWingsOk = true)
    (heval : evalD2WingAA1 (packWingAA1Cfg cfg) b = some r)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    aaMem (boxU b x) r (oxD2WingTarget cfg x) := by
  set u := boxU b x
  have hu : ∀ i : Fin 6, |u i| ≤ 1 := fun i => (boxU_spec hx i).1
  set p := packWingAA1Cfg cfg
  obtain ⟨h1, h2, h4, h5, hlm0, hlm3, hng0, hdc1, htwoDc1, hcm, hcB, hng0B, hcmB, hcVol⟩ :=
    packWingAA1Cfg_sound u hu cfg hlm
  have hy := aaMem_var hx; have hsq := aaMem_sqrVar hx
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4; have hy5
    := hy 5
  have hx0 := hsq 0; have hx1 := hsq 1; have hx2 := hsq 2; have hx3 := hsq 3; have hx4 := hsq 4;
    have hx5 := hsq 5
  have ht18 := aaMem_sub (aaMem_add hx1 hx2) hx3
  have ht22 := aaMem_sub (aaMem_add hx0 hx2) hx4
  have ht25 := aaMem_add hx0 hx1
  have ht26 := aaMem_sub ht25 hx5
  have hd31 := aaMem_mul hu (aaMem_scale4 hx0) (aaMem_mul hu hx1 hx2)
  have hD := aaMem_add (aaMem_sub (aaMem_sub (aaMem_sub hd31 (aaMem_mul hu hx0 (aaMem_sqr hu ht18)))
    (aaMem_mul hu hx1 (aaMem_sqr hu ht22))) (aaMem_mul hu hx2 (aaMem_sqr hu ht26)))
    (aaMem_mul hu (aaMem_mul hu ht18 ht22) ht26)
  have hS := aaMem_add (aaMem_add ht25 hx2) (aaMem_add (aaMem_add hx3 hx4) hx5)
  have hdX0 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx4) (aaMem_sub hx2 hx1))
    (aaMem_mul hu hx3 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx3)) (aaMem_scale3 hx0)))
  have hdX1 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx5) (aaMem_sub hx0 hx2))
    (aaMem_mul hu hx4 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx4)) (aaMem_scale3 hx1)))
  have hdX2 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx4) (aaMem_sub hx0 hx1))
    (aaMem_mul hu hx5 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx5)) (aaMem_scale3 hx2)))
  have hdX3 := aaMem_add (aaMem_mul hu (aaMem_sub hx4 hx2) (aaMem_sub hx1 hx5))
    (aaMem_mul hu hx0 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx0)) (aaMem_scale3 hx3)))
  have hdX5 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx1) (aaMem_sub hx0 hx4))
    (aaMem_mul hu hx2 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx2)) (aaMem_scale3 hx5)))
  have habA := aaMem_add hy1 hy0; have hacA := aaMem_add hy1 hy5; have hbcA := aaMem_add hy0 hy5
  have hUa := aaMem_mul hu (aaMem_mul hu (aaMem_add habA hy5) (aaMem_sub habA hy5))
    (aaMem_mul hu (aaMem_sub hacA hy0) (aaMem_sub hbcA hy1))
  have habB := aaMem_add hy1 hy2; have hacB := aaMem_add hy1 hy3; have hbcB := aaMem_add hy2 hy3
  have hUb := aaMem_mul hu (aaMem_mul hu (aaMem_add habB hy3) (aaMem_sub habB hy3))
    (aaMem_mul hu (aaMem_sub hacB hy2) (aaMem_sub hbcB hy1))
  unfold evalD2WingAA1 at heval; simp only [aaVarAndSqr_eq] at heval
  split at heval
  next invUa invUb invD hiUa hiUb hiD =>
    injection heval with hr; subst hr
    have hinvUa := (aaMem_invPos hu hiUa hUa).2
    have hinvUb := (aaMem_invPos hu hiUb hUb).2
    have hinvD := (aaMem_invPos hu hiD hD).2
    have hc1 := aaMem_add hng0 (aaMem_mul hu hy1 hdc1)
    have hcm2_0 : aaMem u (Bool.casesOn p.lm0 (aaSub p.cmB (aaMul (aaVar 0 (b.lo 0) (b.hi 0))
      p.twoDc1))
        (aaSub p.ng0B (aaMul (aaVar 0 (b.lo 0) (b.hi 0)) p.dc1)))
        (if cfg.lmMask 0 then (gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + (qrVal cfg.cB : ℝ)) -
          x 0 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))
         else ((4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) + (qrVal cfg.cB : ℝ)) - x 0
           * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + gchi1R * -(if cfg.gHalf then (1:ℝ)/2
           else 1))) := by
      rw [hlm0]; cases cfg.lmMask 0
      · exact aaMem_sub hcmB (aaMem_mul hu hy0 htwoDc1)
      · exact aaMem_sub hng0B (aaMem_mul hu hy0 hdc1)
    have hcd0 : aaMem u (Bool.casesOn p.lm0 (aaSub (aaMul p.cmB (aaVar 1 (b.lo 1) (b.hi 1))) (aaMul
      (aaAdd p.ng0 (aaMul (aaVar 1 (b.lo 1) (b.hi 1)) p.dc1)) (aaVar 0 (b.lo 0) (b.hi 0))))
        (aaAdd (aaMul p.ng0 (aaSub (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 0 (b.lo 0) (b.hi 0)))) (aaMul
          p.cB (aaVar 1 (b.lo 1) (b.hi 1)))))
        (if cfg.lmMask 0 then gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) * (x 1 - x 0) + (qrVal
          cfg.cB : ℝ) * x 1
         else ((4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) + (qrVal cfg.cB : ℝ)) * x 1
           -
           (gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + x 1 * (gchi1R * -(if cfg.gHalf then
             (1:ℝ)/2 else 1))) * x 0) := by
      rw [hlm0]; cases cfg.lmMask 0
      · exact aaMem_sub (aaMem_mul hu hcmB hy1) (aaMem_mul hu hc1 hy0)
      · exact aaMem_add (aaMem_mul hu hng0 (aaMem_sub hy1 hy0)) (aaMem_mul hu hcB hy1)
    have hcm2_2 := aaMem_sub hng0 (aaMem_mul hu hy2 hdc1)
    have hcd2 := aaMem_mul hu hng0 (aaMem_sub hy1 hy2)
    have hcm2_3 : aaMem u (Bool.casesOn p.lm3 (aaSub p.cm (aaMul (aaVar 3 (b.lo 3) (b.hi 3))
      p.twoDc1))
        (aaSub p.ng0 (aaMul (aaVar 3 (b.lo 3) (b.hi 3)) p.dc1)))
        (if cfg.lmMask 3 then gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) - x 3 * (gchi1R * -(if
          cfg.gHalf then (1:ℝ)/2 else 1))
         else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) - x 3 * (gchi1R * -(if
           cfg.gHalf then (1:ℝ)/2 else 1) + gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))) := by
      rw [hlm3]; cases cfg.lmMask 3
      · exact aaMem_sub hcm (aaMem_mul hu hy3 htwoDc1)
      · exact aaMem_sub hng0 (aaMem_mul hu hy3 hdc1)
    have hcd3 : aaMem u (Bool.casesOn p.lm3 (aaSub (aaMul p.cm (aaVar 1 (b.lo 1) (b.hi 1))) (aaMul
      (aaAdd p.ng0 (aaMul (aaVar 1 (b.lo 1) (b.hi 1)) p.dc1)) (aaVar 3 (b.lo 3) (b.hi 3))))
        (aaMul p.ng0 (aaSub (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 3 (b.lo 3) (b.hi 3)))))
        (if cfg.lmMask 3 then gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) * (x 1 - x 3)
         else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) * x 1 -
           (gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + x 1 * (gchi1R * -(if cfg.gHalf then
             (1:ℝ)/2 else 1))) * x 3) := by
      rw [hlm3]; cases cfg.lmMask 3
      · exact aaMem_sub (aaMem_mul hu hcm hy1) (aaMem_mul hu hc1 hy3)
      · exact aaMem_mul hu hng0 (aaMem_sub hy1 hy3)
    have hcm2_4 := aaMem_sub hng0 (aaMem_mul hu hy4 hdc1)
    have hcd4 := aaMem_mul hu hng0 (aaMem_sub hy1 hy4)
    have hcm2_5 := aaMem_sub hng0 (aaMem_mul hu hy5 hdc1)
    have hcd5 := aaMem_mul hu hng0 (aaMem_sub hy1 hy5)
    have hopp := aaMem_mul hu hcd4 hy4
    have hnumA := aaMem_add (aaMem_mul hu (aaMem_mul hu hcd0 hy0) hdX2) (aaMem_mul hu (aaMem_mul hu
      hcd5 hy5) hdX3)
    have htermA := aaMem_mul hu hnumA hinvUa
    have hnumB := aaMem_add (aaMem_mul hu (aaMem_mul hu hcd2 hy2) hdX0) (aaMem_mul hu (aaMem_mul hu
      hcd3 hy3) hdX5)
    have htermB := aaMem_mul hu hnumB hinvUb
    have hy1dX1 := aaMem_mul hu hy1 hdX1
    have halg1 := aaMem_add (aaMem_mul hu hy1dX1 hcVol) (aaMem_scale2 (aaMem_sub (aaMem_sub hopp
      htermA) htermB))
    have htwoY1 := aaMem_scale2 hy1
    have hddX0 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx3 hx4) hx5)
    have hddX1 := aaMem_scaleNeg4 (aaMem_mul hu hy1 hx4)
    have hddX2 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx5 hx4) hx3)
    have hddX3 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx0 hx4) hx2)
    have hddX5 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx2 hx4) hx0)
    have hfourY1 := aaMem_scale4 hy1
    have hdUa := aaMem_mul hu hfourY1 (aaMem_sub (aaMem_add hx0 hx5) hx1)
    have hdUb := aaMem_mul hu hfourY1 (aaMem_sub (aaMem_add hx2 hx3) hx1)
    have hmOpp := aaMem_mul hu hcm2_4 hy4
    have hmDnA := aaMem_add (aaMem_mul hu hy0 (aaMem_add (aaMem_mul hu hcm2_0 hdX2) (aaMem_mul hu
      hcd0 hddX2)))
      (aaMem_mul hu hy5 (aaMem_add (aaMem_mul hu hcm2_5 hdX3) (aaMem_mul hu hcd5 hddX3)))
    have hmDnB := aaMem_add (aaMem_mul hu hy2 (aaMem_add (aaMem_mul hu hcm2_2 hdX0) (aaMem_mul hu
      hcd2 hddX0)))
      (aaMem_mul hu hy3 (aaMem_add (aaMem_mul hu hcm2_3 hdX5) (aaMem_mul hu hcd3 hddX5)))
    have hmDTermA := aaMem_mul hu (aaMem_sub hmDnA (aaMem_mul hu htermA hdUa)) hinvUa
    have hmDTermB := aaMem_mul hu (aaMem_sub hmDnB (aaMem_mul hu htermB hdUb)) hinvUb
    have hmAlg1 := aaMem_add (aaMem_mul hu (aaMem_add hdX1 (aaMem_mul hu hy1 hddX1)) hcVol)
      (aaMem_scale2 (aaMem_sub (aaMem_sub hmOpp hmDTermA) hmDTermB))
    rw [oxD2WingTarget_eq_simp cfg x h1 h2 h4 h5]
    exact aaMem_sub (aaMem_mul hu halg1 (aaMem_mul hu hy1dX1 hinvD)) hmAlg1
  next => cases heval

theorem box_split_mem {b : CBox6} (dim : Fin 6) (mid : QR) {x : Fin 6 → ℝ}
    (hx : (tBox b).mem x) :
    (tBox (boxSplitLeft b dim mid)).mem x ∨ (tBox (boxSplitRight b dim mid)).mem x := by
  by_cases hle : x dim ≤ (qrVal mid : ℝ)
  · left; intro i; by_cases hi : i = dim
    · subst hi; simp only [tBox, boxSplitLeft, ↓reduceIte]; exact ⟨(hx i).1, hle⟩
    · simp only [tBox, boxSplitLeft, hi, ↓reduceIte]; exact hx i
  · right; intro i; by_cases hi : i = dim
    · subst hi; simp only [tBox, boxSplitRight, ↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
    · simp only [tBox, boxSplitRight, hi, ↓reduceIte]; exact hx i

theorem checkD2WingBoxAA1Depth_sound (cfg : OxDebtCfg)
    (hlm : (packWingAA1Cfg cfg).lmWingsOk = true) :
    ∀ (d : Nat) (b : CBox6), checkD2WingBoxAA1Depth (packWingAA1Cfg cfg) d b = true →
      ∀ x, (tBox b).mem x → 0 < oxD2WingTarget cfg x
  | 0, b, hchk, x, hx => by
      unfold checkD2WingBoxAA1Depth at hchk
      cases hr : evalD2WingAA1 (packWingAA1Cfg cfg) b with
      | none => simp [hr] at hchk
      | some r =>
          simp only [hr] at hchk
          exact aaPosB_pos (fun i => (boxU_spec hx i).1) (evalD2WingAA1_sound cfg b r hlm hr hx)
            hchk
  | d + 1, b, hchk, x, hx => by
      unfold checkD2WingBoxAA1Depth at hchk
      cases hr : evalD2WingAA1 (packWingAA1Cfg cfg) b with
      | none =>
          simp only [hr, Bool.and_eq_true] at hchk
          rcases box_split_mem (pickSplitDimAA none b) (qrMid (b.lo (pickSplitDimAA none b)) (b.hi
            (pickSplitDimAA none b))) hx with hl | hr'
          · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.1 x hl
          · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.2 x hr'
      | some r =>
          simp only [hr] at hchk
          by_cases hpos : aaPosB r = true
          · exact aaPosB_pos (fun i => (boxU_spec hx i).1)
              (evalD2WingAA1_sound cfg b r hlm hr hx) hpos
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            rcases box_split_mem (pickSplitDimAA (some r) b)
                (qrMid (b.lo (pickSplitDimAA (some r) b)) (b.hi (pickSplitDimAA (some r) b))) hx
                  with hl | hr'
            · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.1 x hl
            · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.2 x hr'

theorem checkD2WingLeafAA1_sound {cfg : OxDebtCfg} {root : CBox6} {lf : LeafD2}
    (hchk : checkD2WingLeafAA1 (packWingAA1Cfg cfg) root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxD2WingTarget cfg x := by
  unfold checkD2WingLeafAA1 at hchk
  simp only [Bool.and_eq_true] at hchk
  exact checkD2WingBoxAA1Depth_sound cfg hchk.1.1.1 4 ⟨lf.lo, lf.hi⟩ hchk.2

/-- Exact drop-in replacement for `FlatJet56.oxD2Wing_pos_of_flat56`! -/
theorem oxD2Wing_pos_of_aa1 (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List LeafD2)) (tree : CompactTree)
    (hbatches : ∀ b ∈ batches, checkD2WingBatchAA1 cfg root b = true)
    (htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree
      = true) :
    ∀ x, (tBox root).mem x → 0 < oxD2WingTarget cfg x := by
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo
    lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxD2WingTarget cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    have hb_ok := ((Bool.and_eq_true _ _).mp (hbatches b hb_mem)).2
    rw [← hbox_eq] at hx
    exact checkD2WingLeafAA1_sound (List.all_eq_true.mp hb_ok lf hlf_b) x hx
  exact checkPlainTree_sound_gen _ _ hcert tree root htree

/-! ## 6. Soundness of Flat-Coordinate `checkD2WingTree` -/

theorem evalD2WingAA1Flat_eq (p : WingAA1Cfg) (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) :
    evalD2WingAA1Flat p l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 =
      evalD2WingAA1 p ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩ := rfl

private theorem tBox_mem_split_left {lo hi : Fin 6 → QR} {k : Fin 6} {mid : QR} {x : Fin 6 → ℝ}
    (hx : (tBox ⟨lo, hi⟩).mem x) (hle : x k ≤ (qrVal mid : ℝ)) :
    (tBox ⟨lo, fun i => if i = k then mid else hi i⟩).mem x := fun j => by
  by_cases h : j = k
  · subst h; simp only [tBox, ↓reduceIte]; exact ⟨(hx j).1, hle⟩
  · simp only [tBox, h, ↓reduceIte]; exact hx j

private theorem tBox_mem_split_right {lo hi : Fin 6 → QR} {k : Fin 6} {mid : QR} {x : Fin 6 → ℝ}
    (hx : (tBox ⟨lo, hi⟩).mem x) (hge : (qrVal mid : ℝ) ≤ x k) :
    (tBox ⟨fun i => if i = k then mid else lo i, hi⟩).mem x := fun j => by
  by_cases h : j = k
  · subst h; simp only [tBox, ↓reduceIte]; exact ⟨hge, (hx j).2⟩
  · simp only [tBox, h, ↓reduceIte]; exact hx j

private theorem checkD2WingTreeAux_sound (cfg : OxDebtCfg)
    (hlm : (packWingAA1Cfg cfg).lmWingsOk = true) :
    ∀ (t : WingSplitTree) (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR),
      checkD2WingTreeAux (packWingAA1Cfg cfg) t l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = true →
      ∀ x, (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem x →
        0 < oxD2WingTarget cfg x := by
  intro t
  induction t with
  | leaf =>
      intro l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hchk x hx
      unfold checkD2WingTreeAux at hchk
      rw [evalD2WingAA1Flat_eq] at hchk
      cases hr : evalD2WingAA1 (packWingAA1Cfg cfg) ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩
        with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
          rw [hr] at hchk
          exact aaPosB_pos (fun i => (boxU_spec hx i).1)
            (evalD2WingAA1_sound cfg ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩ r hlm hr hx)
              hchk
  | node dim mid tl tr ihl ihr =>
      intro l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hchk x hx
      unfold checkD2WingTreeAux at hchk
      match dim with
      | 0 =>
          obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp hchk
          exact (le_total (x 0) (qrVal mid : ℝ)).elim
            (fun h => ihl l0 l1 l2 l3 l4 l5 mid h1 h2 h3 h4 h5 hL x fun j => by
              have hj := tBox_mem_split_left hx h j; fin_cases j <;> exact hj)
            (fun h => ihr mid l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hR x fun j => by
              have hj := tBox_mem_split_right hx h j; fin_cases j <;> exact hj)
      | 1 =>
          obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp hchk
          exact (le_total (x 1) (qrVal mid : ℝ)).elim
            (fun h => ihl l0 l1 l2 l3 l4 l5 h0 mid h2 h3 h4 h5 hL x fun j => by
              have hj := tBox_mem_split_left hx h j; fin_cases j <;> exact hj)
            (fun h => ihr l0 mid l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hR x fun j => by
              have hj := tBox_mem_split_right hx h j; fin_cases j <;> exact hj)
      | 2 =>
          obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp hchk
          exact (le_total (x 2) (qrVal mid : ℝ)).elim
            (fun h => ihl l0 l1 l2 l3 l4 l5 h0 h1 mid h3 h4 h5 hL x fun j => by
              have hj := tBox_mem_split_left hx h j; fin_cases j <;> exact hj)
            (fun h => ihr l0 l1 mid l3 l4 l5 h0 h1 h2 h3 h4 h5 hR x fun j => by
              have hj := tBox_mem_split_right hx h j; fin_cases j <;> exact hj)
      | 3 =>
          obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp hchk
          exact (le_total (x 3) (qrVal mid : ℝ)).elim
            (fun h => ihl l0 l1 l2 l3 l4 l5 h0 h1 h2 mid h4 h5 hL x fun j => by
              have hj := tBox_mem_split_left hx h j; fin_cases j <;> exact hj)
            (fun h => ihr l0 l1 l2 mid l4 l5 h0 h1 h2 h3 h4 h5 hR x fun j => by
              have hj := tBox_mem_split_right hx h j; fin_cases j <;> exact hj)
      | 4 =>
          obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp hchk
          exact (le_total (x 4) (qrVal mid : ℝ)).elim
            (fun h => ihl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 mid h5 hL x fun j => by
              have hj := tBox_mem_split_left hx h j; fin_cases j <;> exact hj)
            (fun h => ihr l0 l1 l2 l3 mid l5 h0 h1 h2 h3 h4 h5 hR x fun j => by
              have hj := tBox_mem_split_right hx h j; fin_cases j <;> exact hj)
      | _ + 5 =>
          obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp hchk
          exact (le_total (x 5) (qrVal mid : ℝ)).elim
            (fun h => ihl l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 mid hL x fun j => by
              have hj := tBox_mem_split_left hx h j; fin_cases j <;> exact hj)
            (fun h => ihr l0 l1 l2 l3 l4 mid h0 h1 h2 h3 h4 h5 hR x fun j => by
              have hj := tBox_mem_split_right hx h j; fin_cases j <;> exact hj)

/-- Zero-waste explicit `WingSplitTree` soundness theorem for `oxD2WingTarget`. -/
theorem oxD2Wing_pos_of_aa1_tree (cfg : OxDebtCfg) (root : CBox6) (t : WingSplitTree)
    (htree : checkD2WingTree cfg t root = true) :
    ∀ x, (tBox root).mem x → 0 < oxD2WingTarget cfg x := by
  unfold checkD2WingTree at htree
  simp only [Bool.and_eq_true] at htree
  have hb_eq : (⟨vec6 (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5),
                 vec6 (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)⟩ :
                   CBox6) = root := by
    cases root; congr 1 <;> (funext i; fin_cases i <;> rfl)
  intro x hx
  rw [← hb_eq] at hx
  exact checkD2WingTreeAux_sound cfg htree.1 t
    (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5)
    (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)
    htree.2 x hx

end Kepler.Nli.OxCompact.Masters
