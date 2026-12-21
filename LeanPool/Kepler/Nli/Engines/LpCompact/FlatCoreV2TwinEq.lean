/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreV2TwinEq — Zero-Mathlib Pointwise Equality Proof
between `FlatCoreV2Kernel` and `FlatCoreV2Spec`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCoreV2`.
Proves exact unconditional pointwise equalities:
- `mkSBox56_eq : mkSBox56 b = mkSBox56Spec b`
- `sVB56_eq : sVB56 box X = sVB56Spec box X`
- `sPB56_eq : sPB56 box X = sPB56Spec box X`
- `sSlackOk56_eq : sSlackOk56 box root = sSlackOk56Spec box root`
- `sEvalRoot56_eq : sEvalRoot56 invPosOnly lit7 box nodes = sEvalRoot56Spec invPosOnly lit7 box nodes`

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad)


/-! ## 1. Primitive `Bool.casesOn` / `Bool.rec` / `Nat` Bridges -/

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_shiftLeft_eq_mul_pow (n k : Nat) : Nat.shiftLeft n k = n * 2 ^ k :=
  Nat.shiftLeft_eq n k

theorem bool_casesOn_ite {α : Type} (c : Bool) (f t : α) :
    Bool.casesOn c f t = if c = true then t else f := by
  cases c <;> rfl

private theorem bool_rec_ite {α : Type} (c : Bool) (f t : α) :
    @Bool.rec (fun _ => α) f t c = if c = true then t else f := by
  cases c <;> rfl

theorem bool_casesOn_ble {α : Type} (a b : Nat) (x y : α) :
    Bool.casesOn (Nat.ble a b) x y = if a ≤ b then y else x := by
  cases h : Nat.ble a b
  · have hne : ¬(a ≤ b) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    simp [hne]
  · simp [Nat.ble_eq.mp h]

private theorem bool_rec_ble {α : Type} (a b : Nat) (x y : α) :
    @Bool.rec (fun _ => α) x y (Nat.ble a b) = if a ≤ b then y else x :=
  bool_casesOn_ble a b x y

theorem bool_casesOn_beq {α : Type} (a b : Nat) (x y : α) :
    Bool.casesOn (Nat.beq a b) x y = if a = b then y else x := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := fun heq => by rw [Nat.beq_eq.mpr heq] at h; cases h
    simp [hne]
  · simp [Nat.beq_eq.mp h]

private theorem bool_rec_beq {α : Type} (a b : Nat) (x y : α) :
    @Bool.rec (fun _ => α) x y (Nat.beq a b) = if a = b then y else x :=
  bool_casesOn_beq a b x y

private theorem nat_ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h, Nat.ble_eq.mpr h]
  · rw [decide_eq_false h]
    cases hb : Nat.ble a b with
    | false => rfl
    | true => exact absurd (Nat.ble_eq.mp hb) h

theorem natCeilShift56K_eq (n : Nat) : natCeilShift56K n = natCeilShift56 n := by
  cases n <;> rfl

private theorem natCeilShift57K_eq (n : Nat) : natCeilShift57K n = natCeilShift57 n := by
  cases n <;> rfl

private theorem natCeilDivK_eq (a b : Nat) : natCeilDivK a b = natCeilDiv a b := rfl

private theorem natMinK_eq (a b : Nat) : natMinK a b = min a b := by
  unfold natMinK
  rw [bool_casesOn_ble]
  by_cases h : a ≤ b
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]

/-! ## 2. `SI` Arithmetic Equality -/

theorem siNegK_eq (I : SI) : siNegK I = siNeg I := by cases I <;> rfl
theorem siDblK_eq (I : SI) : siDblK I = siDbl I := by cases I <;> rfl

theorem siAbsK_eq (I : SI) : siAbsK I = siAbs I := by
  cases I with
  | zero | pos _ _ | neg _ _ => rfl
  | mix a b => exact bool_casesOn_ble a b a b

theorem wAbsK_eq (w : Nat) (I : SI) : wAbsK w I = wAbs w I := by
  cases I with
  | zero | pos _ _ | neg _ _ => rfl
  | mix a b => exact congrArg (w * ·) (bool_casesOn_ble a b a b)

theorem siInflateK_eq (I : SI) (r : Nat) : siInflateK I r = siInflate I r := by
  cases r with
  | zero => rfl
  | succ r' =>
    cases I with
    | zero | mix _ _ => rfl
    | pos a b => exact bool_casesOn_ble (r' + 1) a _ _
    | neg a b => exact bool_casesOn_ble (r' + 1) b _ _

private theorem siAddPK_eq (a b : Nat) (J : SI) : siAddPK a b J = siAddP a b J := by
  cases J with
  | zero | pos _ _ => rfl
  | neg c d =>
    unfold siAddPK siAddP; dsimp only
    rw [bool_rec_ble, bool_rec_ble]; rfl
  | mix c d => exact bool_casesOn_ble c a _ _

private theorem siAddNK_eq (a b : Nat) (J : SI) : siAddNK a b J = siAddN a b J := by
  cases J with
  | zero | neg _ _ => rfl
  | pos c d =>
    unfold siAddNK siAddN; dsimp only
    rw [bool_rec_ble, bool_rec_ble]; rfl
  | mix c d => exact bool_casesOn_ble d b _ _

private theorem siAddMK_eq (a b : Nat) (J : SI) : siAddMK a b J = siAddM a b J := by
  cases J with
  | zero | mix _ _ => rfl
  | pos c d => exact bool_casesOn_ble a c _ _
  | neg c d => exact bool_casesOn_ble b d _ _

theorem siAddK_eq (I J : SI) : siAddK I J = siAdd I J := by
  cases I with
  | zero => rfl
  | pos a b => exact siAddPK_eq a b J
  | neg a b => exact siAddNK_eq a b J
  | mix a b => exact siAddMK_eq a b J

theorem siSubK_eq (I J : SI) : siSubK I J = siSub I J := by
  cases J <;> simp only [siSubK, siSub, siAddK_eq]

private theorem siMulP56K_eq (a b : Nat) (J : SI) : siMulP56K a b J = siMulP56 a b J := by
  cases J <;> rfl

private theorem siMulN56K_eq (a b : Nat) (J : SI) : siMulN56K a b J = siMulN56 a b J := by
  cases J <;> rfl

private theorem siMulM56K_eq (a b : Nat) (J : SI) : siMulM56K a b J = siMulM56 a b J := by
  cases J with
  | zero | pos _ _ | neg _ _ => rfl
  | mix c d =>
    unfold siMulM56K siMulM56; dsimp only
    rw [bool_rec_ble, bool_rec_ble]; rfl

theorem siMul56K_eq (I J : SI) : siMul56K I J = siMul56 I J := by
  cases I with
  | zero => rfl
  | pos a b => exact siMulP56K_eq a b J
  | neg a b => exact siMulN56K_eq a b J
  | mix a b => exact siMulM56K_eq a b J

private theorem bool_casesOn_mod_zero (m q0 : Nat) :
    Bool.casesOn (Nat.beq m 0) (Nat.add q0 1) q0 =
    if (m == 0) = true then q0 else q0 + 1 := by
  cases m <;> rfl

private theorem packQRPosK_eq (num den : Nat) :
    packQRPosK num den =
    let q0 := num / den
    SI.pos q0 (if (num % den == 0) = true then q0 else q0 + 1) :=
  congrArg (SI.pos (num / den)) (bool_casesOn_mod_zero (num % den) (num / den))

private theorem packQRNegK_eq (num den : Nat) :
    packQRNegK num den =
    let q0 := num / den
    SI.neg (if (num % den == 0) = true then q0 else q0 + 1) q0 :=
  congrArg (fun x => SI.neg x (num / den)) (bool_casesOn_mod_zero (num % den) (num / den))

private theorem siPackQR56_posS (n' d' : Nat) :
    siPackQR56 ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ =
      let num := Nat.succ n' * 2 ^ 56
      let den := Nat.succ d' + 1
      let q0 := num / den
      .pos q0 (if num % den == 0 then q0 else q0 + 1) := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem siPackQR56_negS (n d' : Nat) :
    siPackQR56 ⟨Int.negSucc n, Nat.succ d'⟩ =
      let num := (n + 1) * 2 ^ 56
      let den := Nat.succ d' + 1
      let q0 := num / den
      .neg (if num % den == 0 then q0 else q0 + 1) q0 := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem siPackQR56K_posS (n' d' : Nat) :
    siPackQR56K ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ =
      packQRPosK (Nat.succ n' * 2 ^ 56) (Nat.succ d' + 1) := by
  unfold siPackQR56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem siPackQR56K_negS (n d' : Nat) :
    siPackQR56K ⟨Int.negSucc n, Nat.succ d'⟩ =
      packQRNegK ((n + 1) * 2 ^ 56) (Nat.succ d' + 1) := by
  unfold siPackQR56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem siPackQR56_pos0 (n' : Nat) :
    siPackQR56 ⟨Int.ofNat (Nat.succ n'), 0⟩ = .pos (Nat.succ n' * 2 ^ 56) (Nat.succ n' * 2 ^ 56) := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem siPackQR56K_pos0 (n' : Nat) :
    siPackQR56K ⟨Int.ofNat (Nat.succ n'), 0⟩ = .pos (Nat.succ n' * 2 ^ 56) (Nat.succ n' * 2 ^ 56) := by
  unfold siPackQR56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem siPackQR56_neg0 (n : Nat) :
    siPackQR56 ⟨Int.negSucc n, 0⟩ = .neg ((n + 1) * 2 ^ 56) ((n + 1) * 2 ^ 56) := by
  unfold siPackQR56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem siPackQR56K_neg0 (n : Nat) :
    siPackQR56K ⟨Int.negSucc n, 0⟩ = .neg ((n + 1) * 2 ^ 56) ((n + 1) * 2 ^ 56) := by
  unfold siPackQR56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

theorem siPackQR56K_eq (q : QR) : siPackQR56K q = siPackQR56 q := by
  rcases q with ⟨qn, qd⟩
  cases qn with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n' =>
      cases qd with
      | zero => rw [siPackQR56K_pos0, siPackQR56_pos0]
      | succ d' =>
        rw [siPackQR56K_posS, siPackQR56_posS]
        exact packQRPosK_eq (Nat.succ n' * 2 ^ 56) (Nat.succ d' + 1)
  | negSucc n =>
    cases qd with
    | zero => rw [siPackQR56K_neg0, siPackQR56_neg0]
    | succ d' =>
      rw [siPackQR56K_negS, siPackQR56_negS]
      exact packQRNegK_eq ((n + 1) * 2 ^ 56) (Nat.succ d' + 1)

theorem siInv56K_eq (I : SI) : siInv56K I = siInv56 I := by
  cases I with
  | zero | mix _ _ => rfl
  | pos l h => cases l <;> cases h <;> rfl
  | neg l h => cases l <;> cases h <;> rfl

theorem siInvPos56K_eq (I : SI) : siInvPos56K I = siInvPos56 I := by
  cases I with
  | zero | neg _ _ | mix _ _ => rfl
  | pos l h => cases l <;> cases h <;> rfl

private theorem packQRLoNat56K_posS (n d' : Nat) :
    packQRLoNat56K ⟨Int.ofNat n, Nat.succ d'⟩ = (n * 2 ^ 56) / (Nat.succ d' + 1) := by
  unfold packQRLoNat56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem packQRLoNat56_posS (n d' : Nat) :
    packQRLoNat56 ⟨Int.ofNat n, Nat.succ d'⟩ = (n * 2 ^ 56) / (Nat.succ d' + 1) := by
  unfold packQRLoNat56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRLoNat56K_pos0 (n : Nat) :
    packQRLoNat56K ⟨Int.ofNat n, 0⟩ = n * 2 ^ 56 := by
  unfold packQRLoNat56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem packQRLoNat56_pos0 (n : Nat) :
    packQRLoNat56 ⟨Int.ofNat n, 0⟩ = n * 2 ^ 56 := by
  unfold packQRLoNat56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRLoNat56K_eq (q : QR) : packQRLoNat56K q = packQRLoNat56 q := by
  rcases q with ⟨qn, qd⟩
  cases qn with
  | ofNat n =>
    cases qd with
    | zero => rw [packQRLoNat56K_pos0, packQRLoNat56_pos0]
    | succ d' => rw [packQRLoNat56K_posS, packQRLoNat56_posS]
  | negSucc _ => rfl

private theorem packQRUpNat56K_pos0 (n' : Nat) :
    packQRUpNat56K ⟨Int.ofNat (Nat.succ n'), 0⟩ = Nat.succ n' * 2 ^ 56 := by
  unfold packQRUpNat56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem packQRUpNat56_pos0 (n' : Nat) :
    packQRUpNat56 ⟨Int.ofNat (Nat.succ n'), 0⟩ = Nat.succ n' * 2 ^ 56 := by
  unfold packQRUpNat56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRUpNat56K_posS (n' d' : Nat) :
    packQRUpNat56K ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ =
      natCeilDivK (Nat.succ n' * 2 ^ 56) (Nat.succ d' + 1) := by
  unfold packQRUpNat56K; simp only [nat_shiftLeft_eq_mul_pow]; rfl

private theorem packQRUpNat56_posS (n' d' : Nat) :
    packQRUpNat56 ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ =
      natCeilDiv (Nat.succ n' * 2 ^ 56) (Nat.succ d' + 1) := by
  unfold packQRUpNat56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRUpNat56K_eq (q : QR) : packQRUpNat56K q = packQRUpNat56 q := by
  rcases q with ⟨qn, qd⟩
  cases qn with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n' =>
      cases qd with
      | zero => rw [packQRUpNat56K_pos0, packQRUpNat56_pos0]
      | succ d' => rw [packQRUpNat56K_posS, packQRUpNat56_posS, natCeilDivK_eq]
  | negSucc _ => rfl

private theorem sqrtBranch65_have_eq (bLo tLo c : Nat) :
    (have b1 := c
     Bool.casesOn (Nat.ble (Nat.mul b1 b1) tLo)
       (have n1 := Nat.shiftRight (Nat.add bLo (Nat.div tLo bLo)) 1
        Bool.casesOn (Nat.ble (Nat.mul n1 n1) tLo)
          (Bool.casesOn (Nat.ble 2 n1) 0
            (have n2 := Nat.shiftRight (Nat.add n1 (Nat.div tLo n1)) 1
             Bool.casesOn (Nat.ble (Nat.mul n2 n2) tLo) (Nat.sub n2 1) n2))
          n1)
       b1 : @& Nat) =
    (if c * c ≤ tLo then c
     else
       let n1 := Nat.shiftRight (bLo + tLo / bLo) 1
       if n1 * n1 ≤ tLo then n1
       else if n1 > 1 then
         let n2 := Nat.shiftRight (n1 + tLo / n1) 1
         if n2 * n2 ≤ tLo then n2 else n2 - 1
       else 0) := by
  have hgt : ∀ x : Nat, (2 ≤ x) ↔ (x > 1) := fun _ => by omega
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, bool_casesOn_ble, hgt]

private theorem sqrtNewtLoK_eq (bLo tLo : Nat) :
    (have n1 := Nat.shiftRight (Nat.add bLo (Nat.div tLo bLo)) 1
     Bool.casesOn (Nat.ble (Nat.mul n1 n1) tLo)
       (Bool.casesOn (Nat.ble 2 n1) 0
         (have n2 := Nat.shiftRight (Nat.add n1 (Nat.div tLo n1)) 1
          Bool.casesOn (Nat.ble (Nat.mul n2 n2) tLo) (Nat.sub n2 1) n2))
       n1 : @& Nat) =
    (let n1 := Nat.shiftRight (bLo + tLo / bLo) 1
     if n1 * n1 ≤ tLo then n1
     else if n1 > 1 then
       let n2 := Nat.shiftRight (n1 + tLo / n1) 1
       if n2 * n2 ≤ tLo then n2 else n2 - 1
     else 0) := by
  have hgt : ∀ x : Nat, (2 ≤ x) ↔ (x > 1) := fun _ => by omega
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, bool_casesOn_ble, hgt]

private theorem sqrtLoK_eq (bLo tLo : Nat) :
    (Bool.casesOn (Nat.ble (Nat.mul bLo bLo) tLo)
      (Bool.casesOn (Nat.ble 65537 bLo)
        (Bool.casesOn (Nat.ble 1 bLo) 0
          (have n1 := Nat.shiftRight (Nat.add bLo (Nat.div tLo bLo)) 1
           Bool.casesOn (Nat.ble (Nat.mul n1 n1) tLo)
             (Bool.casesOn (Nat.ble 2 n1) 0
               (have n2 := Nat.shiftRight (Nat.add n1 (Nat.div tLo n1)) 1
                Bool.casesOn (Nat.ble (Nat.mul n2 n2) tLo) (Nat.sub n2 1) n2))
             n1))
        (have b1 := Nat.sub bLo 65536
         Bool.casesOn (Nat.ble (Nat.mul b1 b1) tLo)
           (have n1 := Nat.shiftRight (Nat.add bLo (Nat.div tLo bLo)) 1
            Bool.casesOn (Nat.ble (Nat.mul n1 n1) tLo)
              (Bool.casesOn (Nat.ble 2 n1) 0
                (have n2 := Nat.shiftRight (Nat.add n1 (Nat.div tLo n1)) 1
                 Bool.casesOn (Nat.ble (Nat.mul n2 n2) tLo) (Nat.sub n2 1) n2))
              n1)
           b1))
      bLo : @& Nat) =
    (if bLo * bLo ≤ tLo then bLo
     else if 65536 < bLo && (bLo - 65536) * (bLo - 65536) ≤ tLo then bLo - 65536
     else if bLo > 0 then
       let n1 := Nat.shiftRight (bLo + tLo / bLo) 1
       if n1 * n1 ≤ tLo then n1
       else if n1 > 1 then
         let n2 := Nat.shiftRight (n1 + tLo / n1) 1
         if n2 * n2 ≤ tLo then n2 else n2 - 1
       else 0
     else 0) := by
  rw [sqrtBranch65_have_eq bLo tLo (Nat.sub bLo 65536)]
  rw [bool_casesOn_ble, nat_mul_eq, bool_casesOn_ble, bool_casesOn_ble, sqrtNewtLoK_eq bLo tLo]
  by_cases h0 : bLo * bLo ≤ tLo
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h65 : 65537 ≤ bLo
    · have h65' : 65536 < bLo := by omega
      have hbpos : bLo > 0 := by omega
      simp only [h65, ↓reduceIte, h65', decide_true, Bool.true_and]
      by_cases hsq : (bLo - 65536) * (bLo - 65536) ≤ tLo <;> simp [hsq, hbpos]
    · have h65' : ¬(65536 < bLo) := by omega
      have hb0 : (1 ≤ bLo) ↔ (bLo > 0) := by omega
      simp [h65, h65', hb0]

private theorem sqrtHiK_eq (bHi tHi : Nat) :
    (Bool.casesOn (Nat.ble tHi (Nat.mul bHi bHi))
      (have b1 := Nat.add bHi 65536
       Bool.casesOn (Nat.ble tHi (Nat.mul b1 b1))
         (Bool.casesOn (Nat.ble 1 bHi) 0
           (have n1 := Nat.add (Nat.shiftRight (Nat.add bHi (Nat.div tHi bHi)) 1) 1
            Bool.casesOn (Nat.ble tHi (Nat.mul n1 n1))
              (have n2 := Nat.add (Nat.shiftRight (Nat.add n1 (Nat.div tHi n1)) 1) 1
               Bool.casesOn (Nat.ble tHi (Nat.mul n2 n2)) (Nat.add n2 1) n2)
              n1))
         b1)
      bHi : @& Nat) =
    (if tHi ≤ bHi * bHi then bHi
     else if tHi ≤ (bHi + 65536) * (bHi + 65536) then bHi + 65536
     else if bHi > 0 then
       let n1 := Nat.shiftRight (bHi + tHi / bHi) 1 + 1
       if tHi ≤ n1 * n1 then n1
       else
         let n2 := Nat.shiftRight (n1 + tHi / n1) 1 + 1
         if tHi ≤ n2 * n2 then n2 else n2 + 1
     else 0) := by
  have hb0 : (1 ≤ bHi) ↔ (bHi > 0) := by omega
  simp only [bool_casesOn_ble, nat_add_eq, nat_mul_eq, nat_div_eq, hb0]

private theorem sqrtCheckK_eq (sLo0 sHi0 tLo tHi : Nat) :
    Bool.casesOn (Nat.ble 1 sLo0) none
      (Bool.casesOn (Nat.ble sLo0 sHi0) none
        (Bool.casesOn (Nat.ble (Nat.mul sLo0 sLo0) tLo) none
          (Bool.casesOn (Nat.ble tHi (Nat.mul sHi0 sHi0)) none (some (SI.pos sLo0 sHi0))))) =
    if (decide (0 < sLo0) && decide (sLo0 ≤ sHi0) &&
        decide (sLo0 * sLo0 ≤ tLo) && decide (tHi ≤ sHi0 * sHi0)) = true then
      some (SI.pos sLo0 sHi0)
    else none := by
  simp only [bool_casesOn_ble, nat_mul_eq]
  by_cases ha : 1 ≤ sLo0
  · have ha' : 0 < sLo0 := by omega
    by_cases hb : sLo0 ≤ sHi0 <;> by_cases hc : sLo0 * sLo0 ≤ tLo <;> by_cases hd : tHi ≤ sHi0 * sHi0 <;>
      simp [ha, ha', hb, hc, hd]
  · have ha' : ¬(0 < sLo0) := by omega
    simp [ha, ha']

private theorem siSqrtBrBodyK_eq (tLo tHi bLo bHi : Nat) :
    siSqrtBrBodyK tLo tHi bLo bHi =
      let sLo0 :=
        if bLo * bLo ≤ tLo then bLo
        else if 65536 < bLo && (bLo - 65536) * (bLo - 65536) ≤ tLo then bLo - 65536
        else if bLo > 0 then
          let n1 := Nat.shiftRight (bLo + tLo / bLo) 1
          if n1 * n1 ≤ tLo then n1
          else if n1 > 1 then
            let n2 := Nat.shiftRight (n1 + tLo / n1) 1
            if n2 * n2 ≤ tLo then n2 else n2 - 1
          else 0
        else 0
      let sHi0 :=
        if tHi ≤ bHi * bHi then bHi
        else if tHi ≤ (bHi + 65536) * (bHi + 65536) then bHi + 65536
        else if bHi > 0 then
          let n1 := Nat.shiftRight (bHi + tHi / bHi) 1 + 1
          if tHi ≤ n1 * n1 then n1
          else
            let n2 := Nat.shiftRight (n1 + tHi / n1) 1 + 1
            if tHi ≤ n2 * n2 then n2 else n2 + 1
        else 0
      if (0 < sLo0 && sLo0 ≤ sHi0 && sLo0 * sLo0 ≤ tLo && tHi ≤ sHi0 * sHi0) then
        some (SI.pos sLo0 sHi0)
      else none := by
  unfold siSqrtBrBodyK
  rw [sqrtLoK_eq, sqrtHiK_eq]
  exact sqrtCheckK_eq _ _ tLo tHi

theorem siSqrtBr56K_eq (I : SI) (lo hi : QR) : siSqrtBr56K I lo hi = siSqrtBr56 I lo hi := by
  cases I with
  | zero | neg _ _ | mix _ _ => rfl
  | pos il ih =>
    unfold siSqrtBr56K siSqrtBr56
    dsimp only
    rw [bool_rec_ble, bool_rec_ble, bool_rec_ite, bool_rec_ite]
    simp only [nat_shiftLeft_eq_mul_pow, packQRLoNat56K_eq, packQRUpNat56K_eq]
    by_cases hil : 1 ≤ il
    · have hil' : 0 < il := by omega
      by_cases hih : il ≤ ih
      · cases hpos : intIsPos lo.n
        · simp [hil, hil', hih]
        · cases hle : lo.le hi
          · simp [hil, hil', hih]
          · simp only [hil, hil', hih, decide_true, Bool.and_self, ↓reduceIte]
            rw [siSqrtBrBodyK_eq]
      · simp [hil, hil', hih]
    · have hil' : ¬(0 < il) := by omega
      simp [hil, hil']

/-! ## 3. Scalar `atan` Equality -/

private theorem atanPolyLoStep_eq (uLo uHi k restLo : Nat) (pairs : Nat)
    (h : restLo = atanPolyLo56 uLo uHi pairs (k + 2)) :
    atanPolyLoStep uLo uHi k restLo = atanPolyLo56 uLo uHi (pairs + 1) k := by
  unfold atanPolyLoStep atanPolyLo56
  dsimp only
  rw [h, natCeilShift56K_eq, bool_rec_ble]; rfl

private theorem atanPolyHiStep_eq (uLo uHi k restHi : Nat) (pairs : Nat)
    (h : restHi = atanPolyHi56 uLo uHi pairs (k + 2)) :
    atanPolyHiStep uLo uHi k restHi = atanPolyHi56 uLo uHi (pairs + 1) k := by
  unfold atanPolyHiStep atanPolyHi56
  dsimp only
  rw [h, natCeilShift56K_eq, bool_rec_ble]; rfl

private theorem atanLoSmall56K_eq (s : Nat) : atanLoSmall56K s = atanLoSmall56 s := by
  unfold atanLoSmall56K atanLoSmall56
  dsimp only
  rw [natCeilShift56K_eq]
  congr 2
  exact atanPolyLoStep_eq _ _ 0 _ 4 (atanPolyLoStep_eq _ _ 2 _ 3 (atanPolyLoStep_eq _ _ 4 _ 2
    (atanPolyLoStep_eq _ _ 6 _ 1 (atanPolyLoStep_eq _ _ 8 _ 0 rfl))))

private theorem atanHiSmall56K_eq (s : Nat) : atanHiSmall56K s = atanHiSmall56 s := by
  unfold atanHiSmall56K atanHiSmall56
  dsimp only
  rw [natCeilShift56K_eq, natCeilShift56K_eq]
  congr 2
  exact atanPolyHiStep_eq _ _ 0 _ 3 (atanPolyHiStep_eq _ _ 2 _ 2 (atanPolyHiStep_eq _ _ 4 _ 1
    (atanPolyHiStep_eq _ _ 6 _ 0 rfl)))

private theorem atanLoNonNeg56K_eq (q : Nat) : atanLoNonNeg56K q = atanLoNonNeg56 q := by
  unfold atanLoNonNeg56K atanLoNonNeg56
  simp only [nat_shiftLeft_eq_mul_pow, bool_casesOn_ble,
    atanLoSmall56K_eq, atanHiSmall56K_eq, natCeilDivK_eq,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]

private theorem atanHiNonNeg56K_eq (q : Nat) : atanHiNonNeg56K q = atanHiNonNeg56 q := by
  unfold atanHiNonNeg56K atanHiNonNeg56
  simp only [nat_shiftLeft_eq_mul_pow, bool_casesOn_ble,
    atanLoSmall56K_eq, atanHiSmall56K_eq, natCeilDivK_eq,
    nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]

private theorem siAtanValue56K_eq (I : SI) : siAtanValue56K I = siAtanValue56 I := by
  cases I <;> simp only [siAtanValue56K, siAtanValue56, atanLoNonNeg56K_eq, atanHiNonNeg56K_eq]

private theorem siAtanFirst56K_eq (V : SI) : siAtanFirst56K V = siAtanFirst56 V := by
  cases V <;> simp only [siAtanFirst56K, siAtanFirst56, siAbsK_eq, natCeilDivK_eq] <;> rfl

private theorem siCapTight56K_eq (VB : SI) : siCapTight56K VB = siCapTight56 VB := by
  unfold siCapTight56K siCapTight56
  have h2R : siAbs VB + siAbs VB = 2 * siAbs VB := by omega
  cases VB <;>
    simp only [siAbsK_eq, nat_shiftLeft_eq_mul_pow, bool_casesOn_ble,
      natMinK_eq, natCeilDivK_eq, nat_add_eq, nat_mul_eq, h2R]

/-! ## 4. `Tree4` Binary Bit-Dispatch Equality -/

private theorem nat_land_3_lt (i : Nat) : Nat.land i 3 < 4 := by
  have h : Nat.land i 3 = i % 4 := by
    change i &&& 3 = i % 4
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h]; exact Nat.mod_lt i (by decide)

private theorem nat_land_2_of_3 (i : Nat) : Nat.land i 2 = Nat.land (Nat.land i 3) 2 := by
  change i &&& 2 = (i &&& 3) &&& 2
  rw [Nat.and_assoc]; rfl

private theorem nat_land_1_of_3 (i : Nat) : Nat.land i 1 = Nat.land (Nat.land i 3) 1 := by
  change i &&& 1 = (i &&& 3) &&& 1
  rw [Nat.and_assoc]; rfl

private theorem land4_dispatch {α : Type} (i : Nat) (x0 x1 x2 x3 : α) :
    @Bool.rec (fun _ => α)
      (@Bool.rec (fun _ => α) x3 x2 (Nat.beq (Nat.land i 1) 0))
      (@Bool.rec (fun _ => α) x1 x0 (Nat.beq (Nat.land i 1) 0))
      (Nat.beq (Nat.land i 2) 0) =
    match Nat.land i 3 with
    | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3 := by
  rw [nat_land_2_of_3 i, nat_land_1_of_3 i]
  have hlt := nat_land_3_lt i
  rcases h : Nat.land i 3 with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

private theorem tree4GetStep_eq {α : Type} {next : Tree4 α → Nat → Option α}
    (hnext : ∀ t i, next t i = t.get i) :
    ∀ (t : Tree4 α) (i : Nat), tree4GetStep next t i = t.get i
  | .empty, _ => rfl
  | .node val c0 c1 c2 c3, 0 => rfl
  | .node val c0 c1 c2 c3, i + 1 => by
    unfold tree4GetStep Tree4.get
    dsimp only
    rw [bool_rec_beq]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [land4_dispatch (i + 1)]
    rcases Nat.land (i + 1) 3 with _ | _ | _ | _
    · exact hnext c0 _
    · exact hnext c1 _
    · exact hnext c2 _
    · exact hnext c3 _

private theorem tree4GetK_eq {α : Type} (t : Tree4 α) (i : Nat) : tree4GetK t i = t.get i :=
  tree4GetStep_eq (tree4GetStep_eq (tree4GetStep_eq (tree4GetStep_eq
    (tree4GetStep_eq (tree4GetStep_eq (tree4GetStep_eq (tree4GetStep_eq (fun _ _ => rfl)))))))) t i

private theorem tree4SetStep_eq {α : Type} (fuel : Nat) {next : Tree4 α → Nat → α → Tree4 α}
    (hnext : ∀ t i x, next t i x = t.setAux fuel i x) :
    ∀ (t : Tree4 α) (i : Nat) (x : α), tree4SetStep next t i x = t.setAux (fuel + 1) i x
  | .empty, 0, _ => rfl
  | .empty, i + 1, x => by
    unfold tree4SetStep Tree4.setAux
    dsimp only
    rw [bool_rec_beq]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [land4_dispatch (i + 1)]
    rcases Nat.land (i + 1) 3 with _ | _ | _ | _ <;>
      simp only [hnext .empty _ x]
  | .node val c0 c1 c2 c3, 0, _ => rfl
  | .node val c0 c1 c2 c3, i + 1, x => by
    unfold tree4SetStep Tree4.setAux
    dsimp only
    have hne : Nat.beq (i + 1) 0 = false := rfl
    simp only [hne]
    rw [land4_dispatch (i + 1)]
    rcases Nat.land (i + 1) 3 with _ | _ | _ | _
    · simp only [hnext c0 _ x]
    · simp only [hnext c1 _ x]
    · simp only [hnext c2 _ x]
    · simp only [hnext c3 _ x]

private theorem tree4Set8K_eq {α : Type} (t : Tree4 α) (i : Nat) (x : α) :
    tree4Set8K t i x = t.setAux 8 i x :=
  tree4SetStep_eq 7 (tree4SetStep_eq 6 (tree4SetStep_eq 5 (tree4SetStep_eq 4
    (tree4SetStep_eq 3 (tree4SetStep_eq 2 (tree4SetStep_eq 1 (tree4SetStep_eq 0
      (fun _ _ _ => rfl)))))))) t i x

/-! ## 5. Row Sums, `sVB56`, `sPB56`, `sVBPB56K`, `sSlackOk56` Equality -/

private theorem row0SumK_eq (w : SBoxW) (e : SHess6) : row0SumK w e = row0Sum w e := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold row0SumK row0Sum
  cases r3 <;> cases r4 <;> cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem row1SumK_eq (w : SBoxW) (e : SHess6) : row1SumK w e = row1Sum w e := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold row1SumK row1Sum
  cases r3 <;> cases r4 <;> cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem row2SumK_eq (w : SBoxW) (e : SHess6) : row2SumK w e = row2Sum w e := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold row2SumK row2Sum
  cases r3 <;> cases r4 <;> cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem row3SumK_eq (w : SBoxW) (e : SHess6) (r3 : SRow3) :
    row3SumK w e r3 = row3Sum w e r3 := by
  rcases e with ⟨r012, er3, r4, r5⟩
  unfold row3SumK row3Sum
  cases r4 <;> cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem row4SumK_eq (w : SBoxW) (e : SHess6) (r4 : SRow4) :
    row4SumK w e r4 = row4Sum w e r4 := by
  rcases e with ⟨r012, er3, er4, r5⟩
  unfold row4SumK row4Sum
  cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem row5SumK_eq (w : SBoxW) (r5 : SRow5) : row5SumK w r5 = row5Sum w r5 := by
  unfold row5SumK row5Sum
  simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem gradSum56K_eq (w : SBoxW) (g : SVec6) : gradSum56K w g = gradSum56 w g := by
  unfold gradSum56K gradSum56
  simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq]

private theorem hessErr56K_eq (box : SBox56) (e : SHess6) :
    (let w := box.w; let a := box.a
     let e0 := Bool.casesOn a.a0 0 (Nat.mul w.w0 (row0SumK w e))
     let e1 := Bool.casesOn a.a1 0 (Nat.mul w.w1 (row1SumK w e))
     let e2 := Bool.casesOn a.a2 0 (Nat.mul w.w2 (row2SumK w e))
     let e3 := match e.r3 with | none => 0 | some r3 => Nat.mul w.w3 (row3SumK w e r3)
     let e4 := match e.r4 with | none => 0 | some r4 => Nat.mul w.w4 (row4SumK w e r4)
     let e5 := match e.r5 with | none => 0 | some r5 => Nat.mul w.w5 (row5SumK w r5)
     natCeilShift57K (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add e0 e1) e2) e3) e4) e5)) =
    hessErr56 box e := by
  unfold hessErr56
  simp only [bool_casesOn_ite, natCeilShift57K_eq, nat_add_eq, nat_mul_eq,
    row0SumK_eq, row1SumK_eq, row2SumK_eq]
  rcases e with ⟨r012, r3, r4, r5⟩
  cases r3 <;> cases r4 <;> cases r5 <;>
    simp only [row3SumK_eq, row4SumK_eq, row5SumK_eq]

theorem sPB56_eq (box : SBox56) (X : SJet56) : sPB56 box X = sPB56Spec box X := by
  cases X with
  | const _ => rfl
  | lin _ _ => rfl
  | full _ g e =>
    unfold sPB56 sPB56K sPB56Spec
    simp only [bool_casesOn_ite, row0SumK_eq, row1SumK_eq, row2SumK_eq, siInflateK_eq]
    congr 1
    · cases e.r3 <;> simp only [row3SumK_eq]
    · cases e.r4 <;> simp only [row4SumK_eq]
    · cases e.r5 <;> simp only [row5SumK_eq]

private theorem option_casesOn_match {α β : Type} (x : Option α) (n : β) (f : α → β) :
    Option.casesOn x n f = match x with | none => n | some y => f y := by
  cases x <;> rfl

private theorem sFullSumsK_r0 (w : SBoxW) (a : SBoxA) (e : SHess6) :
    (sFullSumsK w a e).r0 = (if a.a0 = true then row0Sum w e else 0) := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold sFullSumsK row0Sum
  cases r3 <;> cases r4 <;> cases r5 <;> cases a.a0 <;>
    simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq] <;> rfl

private theorem sFullSumsK_r1 (w : SBoxW) (a : SBoxA) (e : SHess6) :
    (sFullSumsK w a e).r1 = (if a.a1 = true then row1Sum w e else 0) := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold sFullSumsK row1Sum
  cases r3 <;> cases r4 <;> cases r5 <;> cases a.a1 <;>
    simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq] <;> rfl

private theorem sFullSumsK_r2 (w : SBoxW) (a : SBoxA) (e : SHess6) :
    (sFullSumsK w a e).r2 = (if a.a2 = true then row2Sum w e else 0) := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold sFullSumsK row2Sum
  cases r3 <;> cases r4 <;> cases r5 <;> cases a.a2 <;>
    simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq] <;> rfl

private theorem sFullSumsK_rs3 (w : SBoxW) (a : SBoxA) (e : SHess6) (r3 : SRow3)
    (h : e.r3 = some r3) : (sFullSumsK w a e).rs3 = row3Sum w e r3 := by
  rcases e with ⟨r012, er3, r4, r5⟩; dsimp only at h; subst h
  unfold sFullSumsK row3Sum
  cases r4 <;> cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq] <;> rfl

private theorem sFullSumsK_rs4 (w : SBoxW) (a : SBoxA) (e : SHess6) (r4 : SRow4)
    (h : e.r4 = some r4) : (sFullSumsK w a e).rs4 = row4Sum w e r4 := by
  rcases e with ⟨r012, r3, er4, r5⟩; dsimp only at h; subst h
  unfold sFullSumsK row4Sum
  cases r3 <;> cases r5 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq] <;> rfl

private theorem sFullSumsK_rs5 (w : SBoxW) (a : SBoxA) (e : SHess6) (r5 : SRow5)
    (h : e.r5 = some r5) : (sFullSumsK w a e).rs5 = row5Sum w r5 := by
  rcases e with ⟨r012, r3, r4, er5⟩; dsimp only at h; subst h
  unfold sFullSumsK row5Sum row5SumK
  cases r3 <;> cases r4 <;> simp only [wAbsK_eq, natCeilShift56K_eq, nat_add_eq] <;> rfl

private theorem sFullSumsK_herr (box : SBox56) (e : SHess6) :
    (sFullSumsK box.w box.a e).herr = hessErr56 box e := by
  rcases e with ⟨r012, r3, r4, r5⟩
  unfold sFullSumsK hessErr56
  cases r3 <;> cases r4 <;> cases r5 <;>
    simp only [bool_casesOn_ite, natCeilShift57K_eq, natCeilShift56K_eq,
      wAbsK_eq, nat_add_eq, nat_mul_eq, row0Sum, row1Sum, row2Sum, row3Sum, row4Sum, row5Sum, row5SumK] <;>
    (cases box.a.a0 <;> cases box.a.a1 <;> cases box.a.a2 <;> rfl)

theorem sVB56_eq (box : SBox56) (X : SJet56) : sVB56 box X = sVB56Spec box X := by
  cases X with
  | const _ => rfl
  | lin v g =>
    unfold sVB56 sVB56K sVB56Spec; dsimp only
    rw [gradSum56K_eq, siInflateK_eq]
  | full v g e =>
    unfold sVB56 sVB56K sVB56Spec; dsimp only
    rw [sFullSumsK_herr, gradSum56K_eq, siInflateK_eq]; rfl

private theorem sVBPB56K_eq (box : SBox56) (X : SJet56) :
    sVBPB56K box X = (sVB56Spec box X, sPB56Spec box X) := by
  cases X with
  | const _ => rfl
  | lin v g =>
    unfold sVBPB56K sVB56Spec sPB56Spec; dsimp only
    rw [gradSum56K_eq, siInflateK_eq]
  | full v g e =>
    have hfst : (sVBPB56K box (.full v g e)).1 = sVB56Spec box (.full v g e) := by
      unfold sVBPB56K sVB56Spec; dsimp only
      rw [sFullSumsK_herr, gradSum56K_eq, siInflateK_eq]; rfl
    have hsnd : (sVBPB56K box (.full v g e)).2 = sPB56Spec box (.full v g e) := by
      unfold sVBPB56K sPB56Spec; dsimp only
      simp only [bool_casesOn_ite, siInflateK_eq, sFullSumsK_r0, sFullSumsK_r1, sFullSumsK_r2]
      congr 1
      · cases box.a.a0 <;> rfl
      · cases box.a.a1 <;> rfl
      · cases box.a.a2 <;> rfl
      · cases h3 : e.r3 with
        | none => rfl
        | some r3 => dsimp only; rw [sFullSumsK_rs3 box.w box.a e r3 h3]
      · cases h4 : e.r4 with
        | none => rfl
        | some r4 => dsimp only; rw [sFullSumsK_rs4 box.w box.a e r4 h4]
      · cases h5 : e.r5 with
        | none => rfl
        | some r5 => dsimp only; rw [sFullSumsK_rs5 box.w box.a e r5 h5]
    exact Prod.ext hfst hsnd

theorem sSlackOk56_eq (box : SBox56) (root : SJet56) :
    sSlackOk56 box root = sSlackOk56Spec box root := by
  have hble : ∀ a b : Nat, Nat.ble (Nat.add a 1) b = decide (a < b) := fun a b => by
    rw [nat_add_eq, nat_ble_decide]
    by_cases h : a < b
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  unfold sSlackOk56 sSlackOk56K sSlackOk56Spec
  cases root with
  | const v =>
    cases v with
    | pos lo _ => exact hble 0 lo
    | _ => rfl
  | lin v g =>
    cases v with
    | pos lo _ =>
      dsimp only [SJet56.val, sInfl56]
      rw [gradSum56K_eq, hble]
      rfl
    | _ => rfl
  | full v g e =>
    cases v with
    | pos lo _ =>
      dsimp only [SJet56.val, sInfl56]
      rw [sFullSumsK_herr, gradSum56K_eq, nat_add_eq]
      exact hble _ lo
    | _ => rfl

/-! ## 6. Jet Operation Equalities -/

private theorem addGK_eq (a b : SVec6) : addGK a b = addG a b := by
  unfold addGK addG; simp only [siAddK_eq]

private theorem subGK_eq (a b : SVec6) : subGK a b = subG a b := by
  unfold subGK subG; simp only [siSubK_eq]

private theorem negGK_eq (b : SVec6) : negGK b = negG b := by
  unfold negGK negG; simp only [siNegK_eq]

private theorem mulKGK_eq (a : SVec6) (c : SI) : mulKGK a c = mulKG a c := by
  unfold mulKGK mulKG; simp only [siMul56K_eq]

private theorem addHK_eq (a b : SHess6) : addHK a b = addH a b := by
  rcases a with ⟨a0, a3, a4, a5⟩; rcases b with ⟨b0, b3, b4, b5⟩
  unfold addHK addH addR012 addR3 addR4 addR5
  cases a3 <;> cases b3 <;> cases a4 <;> cases b4 <;> cases a5 <;> cases b5 <;>
    simp only [siAddK_eq]

private theorem negHK_eq (b : SHess6) : negHK b = negH b := by
  rcases b with ⟨b0, b3, b4, b5⟩
  unfold negHK negH negR012 negR3 negR4 negR5
  cases b3 <;> cases b4 <;> cases b5 <;> simp only [siNegK_eq]

private theorem subHK_eq (a b : SHess6) : subHK a b = subH a b := by
  rcases a with ⟨a0, a3, a4, a5⟩; rcases b with ⟨b0, b3, b4, b5⟩
  unfold subHK subH subR012 subR3 subR4 subR5 negR3 negR4 negR5
  cases a3 <;> cases b3 <;> cases a4 <;> cases b4 <;> cases a5 <;> cases b5 <;>
    simp only [siSubK_eq, siNegK_eq]

private theorem mulKHK_eq (e : SHess6) (c : SI) : mulKHK e c = mulKH e c := by
  rcases e with ⟨e0, e3, e4, e5⟩
  unfold mulKHK mulKH
  cases e3 <;> cases e4 <;> cases e5 <;> simp only [siMul56K_eq]

theorem sAddJet56K_eq (A B : SJet56) : sAddJet56K A B = sAddJet56 A B := by
  cases A <;> cases B <;> simp only [sAddJet56K, sAddJet56, siAddK_eq, addGK_eq, addHK_eq]

theorem sSubJet56K_eq (A B : SJet56) : sSubJet56K A B = sSubJet56 A B := by
  cases A <;> cases B <;> simp only [sSubJet56K, sSubJet56, siSubK_eq, subGK_eq, negGK_eq, subHK_eq, negHK_eq]

theorem sMulJetK56K_eq (A : SJet56) (c : SI) : sMulJetK56K A c = sMulJetK56 A c := by
  cases c <;> cases A <;> simp only [sMulJetK56K, sMulJetK56, siMul56K_eq, mulKGK_eq, mulKHK_eq]

private theorem sSqE56K_eq (VA ae pai paj : SI) : sSqE56K VA ae pai paj = sSqE56 VA ae pai paj := by
  unfold sSqE56K sSqE56; simp only [siDblK_eq, siAddK_eq, siMul56K_eq]

private theorem sSqrLinHK_eq (a : SBoxA) (g : SVec6) : sSqrLinHK a g = sSqrLinH a g := by
  unfold sSqrLinHK sSqrLinH
  simp only [bool_casesOn_ite, siDblK_eq, siMul56K_eq]

private theorem sSqrFullHK_eq (a : SBoxA) (VA : SI) (PA : SVec6) (e : SHess6) :
    sSqrFullHK a VA PA e = sSqrFullH a VA PA e := by
  rcases e with ⟨e0, e3, e4, e5⟩
  unfold sSqrFullHK sSqrFullH
  congr 1
  · simp only [sSqE56K_eq]
  · rw [bool_casesOn_ite]; cases e3 <;> simp only [sSqE56K_eq, siDblK_eq, siMul56K_eq]
  · rw [bool_casesOn_ite]; cases e4 <;> simp only [sSqE56K_eq, siDblK_eq, siMul56K_eq]
  · rw [bool_casesOn_ite]; cases e5 <;> simp only [sSqE56K_eq, siDblK_eq, siMul56K_eq]

theorem sSqrJet56K_eq (box : SBox56) (A : SJet56) : sSqrJet56K box A = sSqrJet56 box A := by
  cases A with
  | const v => simp only [sSqrJet56K, sSqrJet56, siMul56K_eq]
  | lin v g => simp only [sSqrJet56K, sSqrJet56, siMul56K_eq, siDblK_eq, sSqrLinHK_eq]
  | full v g e =>
    unfold sSqrJet56K sSqrJet56; dsimp only
    rw [sVBPB56K_eq]
    simp only [siMul56K_eq, siDblK_eq, sSqrFullHK_eq]

private theorem sMulG56K_eq (av bv : SI) (ag bg : SVec6) :
    sMulG56K av bv ag bg = sMulG56 av bv ag bg := by
  unfold sMulG56K sMulG56; simp only [siAddK_eq, siMul56K_eq]

private theorem sMulE56K_eq (VA VB ae be pai paj pbi pbj : SI) :
    sMulE56K VA VB ae be pai paj pbi pbj = sMulE56 VA VB ae be pai paj pbi pbj := by
  unfold sMulE56K sMulE56; simp only [siAddK_eq, siMul56K_eq]

private theorem sMulELin56K_eq (pai paj pbi pbj : SI) :
    sMulELin56K pai paj pbi pbj = sMulELin56 pai paj pbi pbj := by
  unfold sMulELin56K sMulELin56; simp only [siAddK_eq, siMul56K_eq]

private theorem sMulLinHK_eq (a : SBoxA) (PA PB : SVec6) : sMulLinHK a PA PB = sMulLinH a PA PB := by
  unfold sMulLinHK sMulLinH
  simp only [bool_casesOn_ite, sMulELin56K_eq]

private theorem sMulFullHK_eq (a : SBoxA) (VA VB : SI) (PA PB : SVec6) (ae be : SHess6) :
    sMulFullHK a VA VB PA PB ae be = sMulFullH a VA VB PA PB ae be := by
  rcases ae with ⟨a0, a3, a4, a5⟩; rcases be with ⟨b0, b3, b4, b5⟩
  unfold sMulFullHK sMulFullH
  dsimp only
  congr 1
  · simp only [sMulE56K_eq]
  · rw [bool_rec_ite]; cases a3 <;> cases b3 <;> simp only [sMulE56K_eq, Option.getD]
  · rw [bool_rec_ite]; cases a4 <;> cases b4 <;> simp only [sMulE56K_eq, Option.getD]
  · rw [bool_rec_ite]; cases a5 <;> cases b5 <;> simp only [sMulE56K_eq, Option.getD]

theorem sMulJetS56K_eq (box : SBox56) (A B : SJet56) :
    sMulJetS56K box A B = sMulJetS56 box A B := by
  cases A with
  | const av => exact sMulJetK56K_eq B av
  | lin av ag =>
    cases B with
    | const bv => exact sMulJetK56K_eq (.lin av ag) bv
    | lin bv bg => simp only [sMulJetS56K, sMulJetS56, siMul56K_eq, sMulG56K_eq, sMulLinHK_eq]
    | full bv bg be =>
      simp only [sMulJetS56K, sMulJetS56, siMul56K_eq, sMulG56K_eq, sMulFullHK_eq]
      rw [show sVB56K box (.lin av ag) = sVB56Spec box (.lin av ag) from sVB56_eq box _,
          show sPB56K box (.full bv bg be) = sPB56Spec box (.full bv bg be) from sPB56_eq box _]
  | full av ag ae =>
    cases B with
    | const bv => exact sMulJetK56K_eq (.full av ag ae) bv
    | lin bv bg =>
      simp only [sMulJetS56K, sMulJetS56, siMul56K_eq, sMulG56K_eq, sMulFullHK_eq]
      rw [show sVB56K box (.lin bv bg) = sVB56Spec box (.lin bv bg) from sVB56_eq box _,
          show sPB56K box (.full av ag ae) = sPB56Spec box (.full av ag ae) from sPB56_eq box _]
    | full bv bg be =>
      unfold sMulJetS56K sMulJetS56; dsimp only
      rw [sVBPB56K_eq, sVBPB56K_eq]
      simp only [siMul56K_eq, sMulG56K_eq, sMulFullHK_eq]

private theorem sUnaryLinHK_eq (a : SBoxA) (S g : SVec6) : sUnaryLinHK a S g = sUnaryLinH a S g := by
  unfold sUnaryLinHK sUnaryLinH
  simp only [bool_casesOn_ite, siMul56K_eq]

private theorem sUEH56K_eq (uFb ae pai sj : SI) : sUEH56K uFb ae pai sj = sUEH56 uFb ae pai sj := by
  unfold sUEH56K sUEH56; simp only [siAddK_eq, siMul56K_eq]

private theorem sUnaryFullHK_eq (a : SBoxA) (uFb : SI) (S PA : SVec6) (e : SHess6) :
    sUnaryFullHK a uFb S PA e = sUnaryFullH a uFb S PA e := by
  rcases e with ⟨e0, e3, e4, e5⟩
  unfold sUnaryFullHK sUnaryFullH
  congr 1
  · simp only [sUEH56K_eq]
  · rw [bool_casesOn_ite]; cases e3 <;> simp only [sUEH56K_eq, Option.getD]
  · rw [bool_casesOn_ite]; cases e4 <;> simp only [sUEH56K_eq, Option.getD]
  · rw [bool_casesOn_ite]; cases e5 <;> simp only [sUEH56K_eq, Option.getD]

private theorem sUnaryJetWithPB56K_eq (box : SBox56) (A : SJet56) (uV uFv uFb uSb : SI) :
    sUnaryJetWithPB56K box.a A (sPB56Spec box A) uV uFv uFb uSb =
    sUnaryJet56 box A uV uFv uFb uSb := by
  cases A <;> simp only [sUnaryJetWithPB56K, sUnaryJet56, mulKGK_eq, sUnaryLinHK_eq, sUnaryFullHK_eq]

theorem sInvJet56K_eq (invPosOnly : Bool) (box : SBox56) (A : SJet56) :
    sInvJet56K invPosOnly box A = sInvJet56 invPosOnly box A := by
  cases invPosOnly with
  | false =>
    cases A with
    | const v =>
      unfold sInvJet56K sInvJet56; simp only [Bool.false_eq_true, ↓reduceIte, siInv56K_eq]
      cases siInv56 v <;> rfl
    | lin v g =>
      unfold sInvJet56K sInvJet56; dsimp only
      rw [sVBPB56K_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, siInv56K_eq, SJet56.val]
      cases siInv56 v with
      | none => rfl
      | some invV =>
        cases siInv56 (sVB56Spec box (.lin v g)) with
        | none => rfl
        | some invB =>
          simp only [siMul56K_eq, siNegK_eq, siDblK_eq, sUnaryJetWithPB56K_eq]
    | full v g e =>
      unfold sInvJet56K sInvJet56; dsimp only
      rw [sVBPB56K_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, siInv56K_eq, SJet56.val]
      cases siInv56 v with
      | none => rfl
      | some invV =>
        cases siInv56 (sVB56Spec box (.full v g e)) with
        | none => rfl
        | some invB =>
          simp only [siMul56K_eq, siNegK_eq, siDblK_eq, sUnaryJetWithPB56K_eq]
  | true =>
    cases A with
    | const v =>
      unfold sInvJet56K sInvJet56; simp only [↓reduceIte, siInvPos56K_eq]
      cases siInvPos56 v <;> rfl
    | lin v g =>
      unfold sInvJet56K sInvJet56; dsimp only
      rw [sVBPB56K_eq]
      simp only [↓reduceIte, siInvPos56K_eq, SJet56.val]
      cases siInvPos56 v with
      | none => rfl
      | some invV =>
        cases siInvPos56 (sVB56Spec box (.lin v g)) with
        | none => rfl
        | some invB =>
          simp only [siMul56K_eq, siNegK_eq, siDblK_eq, sUnaryJetWithPB56K_eq]
    | full v g e =>
      unfold sInvJet56K sInvJet56; dsimp only
      rw [sVBPB56K_eq]
      simp only [↓reduceIte, siInvPos56K_eq, SJet56.val]
      cases siInvPos56 v with
      | none => rfl
      | some invV =>
        cases siInvPos56 (sVB56Spec box (.full v g e)) with
        | none => rfl
        | some invB =>
          simp only [siMul56K_eq, siNegK_eq, siDblK_eq, sUnaryJetWithPB56K_eq]

theorem sSqrtJet56K_eq (box : SBox56) (p0 p1 p2 p3 : QR) (A : SJet56) :
    sSqrtJet56K box p0 p1 p2 p3 A = sSqrtJet56 box p0 p1 p2 p3 A := by
  unfold sSqrtJet56K sSqrtJet56; dsimp only
  rw [sVBPB56K_eq]
  simp only [siSqrtBr56K_eq, siInvPos56K_eq, siDblK_eq, siNegK_eq, siMul56K_eq, sUnaryJetWithPB56K_eq]
  cases siSqrtBr56 A.val p0 p1 with
  | none => rfl
  | some uV =>
    dsimp only
    cases siSqrtBr56 (sVB56Spec box A) p2 p3 with
    | none => rfl
    | some uB =>
      dsimp only
      cases siInvPos56 (siDbl uV) with
      | none => rfl
      | some uFv =>
        dsimp only
        cases siInvPos56 (siDbl uB) with
        | none => rfl
        | some uFb =>
          dsimp only
          cases siInvPos56 (siDbl (sVB56Spec box A)) <;> rfl

theorem sAtanJet56K_eq (box : SBox56) (A : SJet56) :
    sAtanJet56K box A = sAtanJet56 box A := by
  unfold sAtanJet56K sAtanJet56; dsimp only
  rw [sVBPB56K_eq]
  simp only [siAtanValue56K_eq, siAtanFirst56K_eq, siCapTight56K_eq, sUnaryJetWithPB56K_eq]

/-! ## 7. DAG Rule, Loop, `sEvalRoot56`, and `mkSBox56` Equalities -/

private theorem mkCoordS56K_eq (box : SBox56) (k : Nat) :
    mkCoordS56K box k = mkCoordS56 box k := by
  rcases box with ⟨c, w, ⟨a0, a1, a2, a3, a4, a5⟩⟩
  rcases k with _ | _ | _ | _ | _ | _ | k'
  · cases a0 <;> rfl
  · cases a1 <;> rfl
  · cases a2 <;> rfl
  · cases a3 <;> rfl
  · cases a4 <;> rfl
  · cases a5 <;> rfl
  · unfold mkCoordS56K mkCoordS56
    simp only [bool_casesOn_ble, bool_casesOn_beq]
    have h1 : ¬(k' + 6 ≤ 2) := by omega
    have h2 : k' + 6 ≠ 3 := by omega
    have h3 : k' + 6 ≠ 4 := by omega
    have h4 : k' + 6 ≠ 5 := by omega
    simp [h1, h2, h3, h4]

private theorem sRule56K_eq (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (pre : Tree4 SJet56) (nd : NNode 6) :
    sRule56K invPosOnly lit7 box pre nd = sRule56 invPosOnly lit7 box pre nd := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | op'
  · exact congrArg (fun x => some (SJet56.const x)) (siPackQR56K_eq p0)
  · exact mkCoordS56K_eq box a
  · unfold sRule56K sRule56; dsimp only
    rw [tree4GetK_eq, tree4GetK_eq]
    cases pre.get a <;> cases pre.get b <;> simp [sAddJet56K_eq] <;> rfl
  · unfold sRule56K sRule56; dsimp only
    rw [tree4GetK_eq, tree4GetK_eq]
    cases pre.get a <;> cases pre.get b <;> simp [sSubJet56K_eq] <;> rfl
  · unfold sRule56K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 : Nat) = 4 from rfl,
      show Nat.ble 4 3 = false from rfl, show Nat.beq 4 4 = true from rfl, bool_rec_beq a b]
    by_cases hab : a = b
    · simp only [hab, beq_self_eq_true, ↓reduceIte, tree4GetK_eq]
      cases pre.get b <;> simp [sSqrJet56K_eq] <;> rfl
    · simp only [beq_iff_eq, hab, ↓reduceIte, tree4GetK_eq]
      cases pre.get a <;> cases pre.get b <;> simp [sMulJetS56K_eq] <;> rfl
  · unfold sRule56K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 + 1 : Nat) = 5 from rfl,
      show Nat.ble 5 3 = false from rfl, show Nat.beq 5 4 = false from rfl,
      show Nat.beq 5 5 = true from rfl, tree4GetK_eq]
    cases pre.get a <;> simp [sInvJet56K_eq] <;> rfl
  · unfold sRule56K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 6 from rfl,
      show Nat.ble 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl,
      show Nat.beq 6 5 = false from rfl, show Nat.beq 6 6 = true from rfl, tree4GetK_eq]
    cases pre.get a <;> simp [sSqrtJet56K_eq] <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · unfold sRule56K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 11 from rfl,
      show Nat.ble 11 3 = false from rfl, show Nat.beq 11 4 = false from rfl,
      show Nat.beq 11 5 = false from rfl, show Nat.beq 11 6 = false from rfl,
      show Nat.beq 11 7 = false from rfl, show Nat.beq 11 11 = true from rfl, tree4GetK_eq]
    cases pre.get a <;> simp [sAtanJet56K_eq] <;> rfl
  · unfold sRule56K sRule56
    simp only [bool_casesOn_ble, bool_casesOn_beq]
    have h1 : ¬(op' + 12 ≤ 3) := by omega
    have h2 : op' + 12 ≠ 4 := by omega
    have h3 : op' + 12 ≠ 5 := by omega
    have h4 : op' + 12 ≠ 6 := by omega
    have h5 : op' + 12 ≠ 7 := by omega
    have h6 : op' + 12 ≠ 11 := by omega
    simp [h1, h2, h3, h4, h5, h6]

private theorem pKidsOKK_eq (len : Nat) (nd : NNode 6) : pKidsOKK len nd = pKidsOK len nd := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
  have ha : Nat.ble (Nat.add a 1) len = decide (a < len) := by
    rw [nat_add_eq, nat_ble_decide]
    by_cases h : a < len
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hb : Nat.ble (Nat.add b 1) len = decide (b < len) := by
    rw [nat_add_eq, nat_ble_decide]
    by_cases h : b < len
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hab : Bool.casesOn (Nat.ble (Nat.add a 1) len) false (Nat.ble (Nat.add b 1) len) =
      (decide (a < len) && decide (b < len)) := by
    rw [ha, hb]; cases decide (a < len) <;> rfl
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | op'
  · rfl
  · rfl
  · exact hab
  · exact hab
  · exact hab
  · exact ha
  · exact ha
  · rfl
  · exact ha
  · exact hab
  · exact ha
  · unfold pKidsOKK pKidsOK
    simp only [bool_casesOn_ble, bool_casesOn_beq]
    have h1 : ¬(op' + 11 ≤ 1) := by omega
    have h2 : ¬(op' + 11 ≤ 4) := by omega
    have h3 : op' + 11 ≠ 7 := by omega
    have h4 : ¬(op' + 11 ≤ 6) := by omega
    have h5 : op' + 11 ≠ 8 := by omega
    have h6 : op' + 11 ≠ 10 := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    rw [← bool_casesOn_ble]
    exact hab

private theorem nat_land_15_eq_mod (i : Nat) : Nat.land i 15 = i % 16 := by
  change i &&& 15 = i % 16
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_shiftRight_4_eq_div (i : Nat) : Nat.shiftRight i 4 = i / 16 :=
  Nat.shiftRight_eq_div_pow i 4

private theorem nat_shiftRight_3_eq_div (i : Nat) : Nat.shiftRight i 3 = i / 8 :=
  Nat.shiftRight_eq_div_pow i 3

private theorem nat_shiftRight_2_eq_div (i : Nat) : Nat.shiftRight i 2 = i / 4 :=
  Nat.shiftRight_eq_div_pow i 2

private theorem nat_land_bit_of_15 (i m : Nat) (hm : m &&& 15 = m) :
    Nat.land i m = Nat.land (Nat.land i 15) m := by
  change i &&& m = (i &&& 15) &&& m
  rw [Nat.and_assoc, Nat.and_comm 15 m, hm]

private theorem bits16_inj_aux (a b : Nat) (ha : a < 16) (hb : b < 16)
    (h8 : Nat.beq (Nat.land a 8) 0 = Nat.beq (Nat.land b 8) 0)
    (h4 : Nat.beq (Nat.land a 4) 0 = Nat.beq (Nat.land b 4) 0)
    (h2 : Nat.beq (Nat.land a 2) 0 = Nat.beq (Nat.land b 2) 0)
    (h1 : Nat.beq (Nat.land a 1) 0 = Nat.beq (Nat.land b 1) 0) : a = b := by
  have hcheck : ∀ x y : Fin 16,
      (Nat.beq (Nat.land x.val 8) 0 == Nat.beq (Nat.land y.val 8) 0 &&
       Nat.beq (Nat.land x.val 4) 0 == Nat.beq (Nat.land y.val 4) 0 &&
       Nat.beq (Nat.land x.val 2) 0 == Nat.beq (Nat.land y.val 2) 0 &&
       Nat.beq (Nat.land x.val 1) 0 == Nat.beq (Nat.land y.val 1) 0) = true →
      x.val = y.val := by
    decide
  exact hcheck ⟨a, ha⟩ ⟨b, hb⟩ (by
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    exact ⟨⟨⟨h8, h4⟩, h2⟩, h1⟩)

private theorem land15_eq_of_bits {i j : Nat}
    (h8 : Nat.beq (Nat.land i 8) 0 = Nat.beq (Nat.land j 8) 0)
    (h4 : Nat.beq (Nat.land i 4) 0 = Nat.beq (Nat.land j 4) 0)
    (h2 : Nat.beq (Nat.land i 2) 0 = Nat.beq (Nat.land j 2) 0)
    (h1 : Nat.beq (Nat.land i 1) 0 = Nat.beq (Nat.land j 1) 0) :
    Nat.land i 15 = Nat.land j 15 := by
  rw [nat_land_bit_of_15 i 8 rfl, nat_land_bit_of_15 j 8 rfl] at h8
  rw [nat_land_bit_of_15 i 4 rfl, nat_land_bit_of_15 j 4 rfl] at h4
  rw [nat_land_bit_of_15 i 2 rfl, nat_land_bit_of_15 j 2 rfl] at h2
  rw [nat_land_bit_of_15 i 1 rfl, nat_land_bit_of_15 j 1 rfl] at h1
  rw [nat_land_15_eq_mod i, nat_land_15_eq_mod j] at h8 h4 h2 h1 ⊢
  exact bits16_inj_aux (i % 16) (j % 16) (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide)) h8 h4 h2 h1

private theorem block16Get_block16Set {α : Type} (b : Block16 α) (i j : Nat) (v : α) :
    block16Get (block16Set b j v) i =
      if Nat.land i 15 = Nat.land j 15 then v else block16Get b i := by
  unfold block16Get block16Set
  by_cases h8 : Nat.beq (Nat.land i 8) 0 = Nat.beq (Nat.land j 8) 0
  · by_cases h4 : Nat.beq (Nat.land i 4) 0 = Nat.beq (Nat.land j 4) 0
    · by_cases h2 : Nat.beq (Nat.land i 2) 0 = Nat.beq (Nat.land j 2) 0
      · by_cases h1 : Nat.beq (Nat.land i 1) 0 = Nat.beq (Nat.land j 1) 0
        · have heq : Nat.land i 15 = Nat.land j 15 := land15_eq_of_bits h8 h4 h2 h1
          simp only [heq, ↓reduceIte]
          rw [← h8, ← h4, ← h2, ← h1]
          cases Nat.beq (Nat.land i 8) 0 <;> cases Nat.beq (Nat.land i 4) 0 <;>
            cases Nat.beq (Nat.land i 2) 0 <;> cases Nat.beq (Nat.land i 1) 0 <;> rfl
        · have hne : Nat.land i 15 ≠ Nat.land j 15 := fun h => h1 (by rw [nat_land_bit_of_15 i 1 rfl, nat_land_bit_of_15 j 1 rfl, h])
          simp only [hne, ↓reduceIte, ← h8, ← h4, ← h2]
          cases Nat.beq (Nat.land i 8) 0 <;> cases Nat.beq (Nat.land i 4) 0 <;>
            cases Nat.beq (Nat.land i 2) 0 <;> cases hi1 : Nat.beq (Nat.land i 1) 0 <;>
            cases hj1 : Nat.beq (Nat.land j 1) 0 <;>
            first | rfl | exact absurd (hi1.trans hj1.symm) h1
      · have hne : Nat.land i 15 ≠ Nat.land j 15 := fun h => h2 (by rw [nat_land_bit_of_15 i 2 rfl, nat_land_bit_of_15 j 2 rfl, h])
        simp only [hne, ↓reduceIte, ← h8, ← h4]
        cases Nat.beq (Nat.land i 8) 0 <;> cases Nat.beq (Nat.land i 4) 0 <;>
          cases hi2 : Nat.beq (Nat.land i 2) 0 <;> cases hj2 : Nat.beq (Nat.land j 2) 0 <;>
          (first | exact absurd (hi2.trans hj2.symm) h2 |
            (cases Nat.beq (Nat.land i 1) 0 <;> cases Nat.beq (Nat.land j 1) 0 <;> rfl))
    · have hne : Nat.land i 15 ≠ Nat.land j 15 := fun h => h4 (by rw [nat_land_bit_of_15 i 4 rfl, nat_land_bit_of_15 j 4 rfl, h])
      simp only [hne, ↓reduceIte, ← h8]
      cases Nat.beq (Nat.land i 8) 0 <;>
        cases hi4 : Nat.beq (Nat.land i 4) 0 <;> cases hj4 : Nat.beq (Nat.land j 4) 0 <;>
        (first | exact absurd (hi4.trans hj4.symm) h4 |
          (cases Nat.beq (Nat.land i 2) 0 <;> cases Nat.beq (Nat.land j 2) 0 <;>
           cases Nat.beq (Nat.land i 1) 0 <;> cases Nat.beq (Nat.land j 1) 0 <;> rfl))
  · have hne : Nat.land i 15 ≠ Nat.land j 15 := fun h => h8 (by rw [nat_land_bit_of_15 i 8 rfl, nat_land_bit_of_15 j 8 rfl, h])
    simp only [hne, ↓reduceIte]
    cases hi8 : Nat.beq (Nat.land i 8) 0 <;> cases hj8 : Nat.beq (Nat.land j 8) 0
    · exact absurd (hi8.trans hj8.symm) h8
    · cases Nat.beq (Nat.land j 4) 0 <;> cases Nat.beq (Nat.land j 2) 0 <;> cases Nat.beq (Nat.land j 1) 0 <;>
        (cases Nat.beq (Nat.land i 4) 0 <;> cases Nat.beq (Nat.land i 2) 0 <;> cases Nat.beq (Nat.land i 1) 0 <;> rfl)
    · cases Nat.beq (Nat.land j 4) 0 <;> cases Nat.beq (Nat.land j 2) 0 <;> cases Nat.beq (Nat.land j 1) 0 <;>
        (cases Nat.beq (Nat.land i 4) 0 <;> cases Nat.beq (Nat.land i 2) 0 <;> cases Nat.beq (Nat.land i 1) 0 <;> rfl)
    · exact absurd (hi8.trans hj8.symm) h8

private theorem nat_land_7_lt (i : Nat) : Nat.land i 7 < 8 := by
  have h : Nat.land i 7 = i % 8 := by
    change i &&& 7 = i % 8
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h]; exact Nat.mod_lt i (by decide)

private theorem nat_land_bit_of_7 (i m : Nat) (hm : m &&& 7 = m) :
    Nat.land i m = Nat.land (Nat.land i 7) m := by
  change i &&& m = (i &&& 7) &&& m
  rw [Nat.and_assoc, Nat.and_comm 7 m, hm]

private theorem nat_cases_8 (n : Nat) (hn : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  omega

private theorem nat_cases_4 (n : Nat) (hn : n < 4) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  omega

private theorem land8_dispatch {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : α) :
    @Bool.rec (fun _ => α)
      (@Bool.rec (fun _ => α)
        (@Bool.rec (fun _ => α) x7 x6 (Nat.beq (Nat.land i 1) Nat.zero))
        (@Bool.rec (fun _ => α) x5 x4 (Nat.beq (Nat.land i 1) Nat.zero))
        (Nat.beq (Nat.land i 2) Nat.zero))
      (@Bool.rec (fun _ => α)
        (@Bool.rec (fun _ => α) x3 x2 (Nat.beq (Nat.land i 1) Nat.zero))
        (@Bool.rec (fun _ => α) x1 x0 (Nat.beq (Nat.land i 1) Nat.zero))
        (Nat.beq (Nat.land i 2) Nat.zero))
      (Nat.beq (Nat.land i 4) Nat.zero) =
    if Nat.land i 7 = 0 then x0 else
    if Nat.land i 7 = 1 then x1 else
    if Nat.land i 7 = 2 then x2 else
    if Nat.land i 7 = 3 then x3 else
    if Nat.land i 7 = 4 then x4 else
    if Nat.land i 7 = 5 then x5 else
    if Nat.land i 7 = 6 then x6 else x7 := by
  rw [nat_land_bit_of_7 i 4 rfl, nat_land_bit_of_7 i 2 rfl, nat_land_bit_of_7 i 1 rfl]
  rcases nat_cases_8 (Nat.land i 7) (nat_land_7_lt i) with h | h | h | h | h | h | h | h <;>
    (simp only [h, Nat.reduceEqDiff, eq_self, ↓reduceIte]; rfl)

private theorem nat_div8_mod8_eq {i j : Nat} (hd : i / 8 = j / 8) (hm : i % 8 = j % 8) : i = j := by
  omega

private theorem nat_div4_mod4_eq {i j : Nat} (hd : i / 4 = j / 4) (hm : i % 4 = j % 4) : i = j := by
  omega

private theorem tree8GetStep_tree8SetStep {α : Type} (d : α) (bound : Nat)
    {gnext : Tree8 α → Nat → α} {snext : Tree8 α → Nat → α → Tree8 α}
    (hg_empty : ∀ k, gnext .empty k = d)
    (hnext : ∀ t j i x, j < bound → gnext (snext t j x) i = if i = j then x else gnext t i) :
    ∀ (t : Tree8 α) (j i : Nat) (x : α), j < 8 * bound →
      tree8GetStep d gnext (tree8SetStep d snext t j x) i = if i = j then x else tree8GetStep d gnext t i := by
  intro t j i x hj
  have hj_div : Nat.shiftRight j 3 < bound := by
    rw [nat_shiftRight_3_eq_div]; omega
  cases t with
  | empty =>
    cases j with
    | zero =>
      cases i with
      | zero => rfl
      | succ i' =>
        unfold tree8SetStep tree8GetStep; dsimp only
        have hj0 : Nat.beq 0 Nat.zero = true := rfl
        have hine : Nat.beq (i' + 1) Nat.zero = false := rfl
        rw [hj0]; dsimp only; rw [hine]; dsimp only
        rw [land8_dispatch (i' + 1)]
        have hne : i' + 1 ≠ 0 := Nat.succ_ne_zero i'
        simp only [hne, ↓reduceIte]
        rcases nat_cases_8 (Nat.land (i' + 1) 7) (nat_land_7_lt (i' + 1)) with hi | hi | hi | hi | hi | hi | hi | hi <;>
          (simp only [hi, Nat.reduceEqDiff, eq_self, ↓reduceIte]; exact hg_empty _)
    | succ j' =>
      cases i with
      | zero =>
        unfold tree8SetStep tree8GetStep; dsimp only
        have hjne : Nat.beq (j' + 1) Nat.zero = false := rfl
        rw [hjne]; dsimp only
        have hne : (0 : Nat) ≠ j' + 1 := Nat.zero_ne_add_one j'
        simp only [hne, ↓reduceIte]
        rcases Nat.beq (Nat.land (j' + 1) 4) Nat.zero <;>
          rcases Nat.beq (Nat.land (j' + 1) 2) Nat.zero <;>
          rcases Nat.beq (Nat.land (j' + 1) 1) Nat.zero <;> rfl
      | succ i' =>
        unfold tree8SetStep tree8GetStep
        dsimp only
        have hjne : Nat.beq (j' + 1) Nat.zero = false := rfl
        have hine : Nat.beq (i' + 1) Nat.zero = false := rfl
        simp only [hjne, hine]
        change _ = if i' + 1 = j' + 1 then x else d
        rw [land8_dispatch (j' + 1)]
        have hli : Nat.land (i' + 1) 7 = (i' + 1) % 8 := by
          change (i' + 1) &&& 7 = (i' + 1) % 8
          rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have hlj : Nat.land (j' + 1) 7 = (j' + 1) % 8 := by
          change (j' + 1) &&& 7 = (j' + 1) % 8
          rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        rcases nat_cases_8 (Nat.land (j' + 1) 7) (nat_land_7_lt (j' + 1)) with
          hm_j | hm_j | hm_j | hm_j | hm_j | hm_j | hm_j | hm_j <;>
        ( simp only [hm_j, Nat.reduceEqDiff, eq_self, ↓reduceIte]
          rw [land8_dispatch (i' + 1)]
          rcases nat_cases_8 (Nat.land (i' + 1) 7) (nat_land_7_lt (i' + 1)) with
            hm_i | hm_i | hm_i | hm_i | hm_i | hm_i | hm_i | hm_i <;>
          ( simp only [hm_i, Nat.reduceEqDiff, eq_self, ↓reduceIte]
            first
            | (rw [hg_empty]; have hne : i' ≠ j' := (by omega); simp [hne])
            | (rw [hnext .empty _ _ x hj_div, hg_empty,
                 nat_shiftRight_3_eq_div, nat_shiftRight_3_eq_div];
               by_cases hdiv : (i' + 1) / 8 = (j' + 1) / 8
               · have heq : i' = j' := by omega
                 simp [heq]
               · have hne : i' ≠ j' := by omega
                 simp [hdiv, hne]) ) )
  | node val c0 c1 c2 c3 c4 c5 c6 c7 =>
    cases j with
    | zero =>
      cases i with
      | zero => rfl
      | succ i' =>
        unfold tree8SetStep tree8GetStep; dsimp only
        have hine : Nat.beq (i' + 1) Nat.zero = false := rfl
        rw [hine]; rfl
    | succ j' =>
      cases i with
      | zero =>
        unfold tree8SetStep tree8GetStep; dsimp only
        have hjne : Nat.beq (j' + 1) Nat.zero = false := rfl
        rw [hjne]; dsimp only
        have hne : (0 : Nat) ≠ j' + 1 := Nat.zero_ne_add_one j'
        simp only [hne, ↓reduceIte]
        rcases Nat.beq (Nat.land (j' + 1) 4) Nat.zero <;>
          rcases Nat.beq (Nat.land (j' + 1) 2) Nat.zero <;>
          rcases Nat.beq (Nat.land (j' + 1) 1) Nat.zero <;> rfl
      | succ i' =>
        unfold tree8SetStep tree8GetStep
        dsimp only
        have hjne : Nat.beq (j' + 1) Nat.zero = false := rfl
        have hine : Nat.beq (i' + 1) Nat.zero = false := rfl
        simp only [hjne, hine]
        rw [land8_dispatch (j' + 1)]
        have hli : Nat.land (i' + 1) 7 = (i' + 1) % 8 := by
          change (i' + 1) &&& 7 = (i' + 1) % 8
          rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have hlj : Nat.land (j' + 1) 7 = (j' + 1) % 8 := by
          change (j' + 1) &&& 7 = (j' + 1) % 8
          rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        rcases nat_cases_8 (Nat.land (j' + 1) 7) (nat_land_7_lt (j' + 1)) with
          hm_j | hm_j | hm_j | hm_j | hm_j | hm_j | hm_j | hm_j <;>
        ( simp only [hm_j, Nat.reduceEqDiff, eq_self, ↓reduceIte]
          rw [land8_dispatch (i' + 1), land8_dispatch (i' + 1)]
          rcases nat_cases_8 (Nat.land (i' + 1) 7) (nat_land_7_lt (i' + 1)) with
            hm_i | hm_i | hm_i | hm_i | hm_i | hm_i | hm_i | hm_i <;>
          ( simp only [hm_i, Nat.reduceEqDiff, eq_self, ↓reduceIte]
            first
            | (have hne : i' ≠ j' := (by omega); simp [hne])
            | (rw [hnext _ _ _ x hj_div,
                 nat_shiftRight_3_eq_div, nat_shiftRight_3_eq_div];
               by_cases hdiv : (i' + 1) / 8 = (j' + 1) / 8
               · have heq : i' = j' := by omega
                 simp [heq]
               · have hne : i' ≠ j' := by omega
                 simp [hdiv, hne]) ) )

private theorem tree8GetDef_tree8Set5 {α : Type} (d : α) (t : Tree8 α) (j i : Nat) (x : α)
    (hj : j < 4096) :
    tree8GetDef d (tree8Set5 d t j x) i = if i = j then x else tree8GetDef d t i := by
  have h1 : ∀ (t1 : Tree8 α) (j1 i1 : Nat) (x1 : α), j1 < 1 →
      tree8GetStep d (fun _ _ => d) (tree8SetStep d (fun t _ _ => t) t1 j1 x1) i1 =
        if i1 = j1 then x1 else tree8GetStep d (fun _ _ => d) t1 i1 := by
    intro t1 j1 i1 x1 hj1
    have hj0 : j1 = 0 := by omega
    subst hj0
    cases t1 with
    | empty =>
      cases i1 with
      | zero => rfl
      | succ i' =>
        unfold tree8SetStep tree8GetStep; dsimp only
        have hb0 : Nat.beq 0 Nat.zero = true := rfl
        have hbi : Nat.beq (i' + 1) Nat.zero = false := rfl
        rw [hb0]; dsimp only; rw [hbi]; dsimp only
        have hne : i' + 1 ≠ 0 := Nat.succ_ne_zero i'
        simp only [hne, ↓reduceIte]
        rcases Nat.beq (Nat.land (i' + 1) 4) Nat.zero <;>
          rcases Nat.beq (Nat.land (i' + 1) 2) Nat.zero <;>
          rcases Nat.beq (Nat.land (i' + 1) 1) Nat.zero <;> rfl
    | node val c0 c1 c2 c3 c4 c5 c6 c7 =>
      cases i1 with
      | zero => rfl
      | succ i' =>
        unfold tree8SetStep tree8GetStep; dsimp only
        have hb0 : Nat.beq 0 Nat.zero = true := rfl
        have hbi : Nat.beq (i' + 1) Nat.zero = false := rfl
        rw [hb0]; dsimp only; rw [hbi]; dsimp only
        have hne : i' + 1 ≠ 0 := Nat.succ_ne_zero i'
        simp only [hne, ↓reduceIte]
  have h2 := tree8GetStep_tree8SetStep d 1 (fun _ => rfl) h1
  have h3 := tree8GetStep_tree8SetStep d 8 (fun _ => rfl) h2
  have h4 := tree8GetStep_tree8SetStep d 64 (fun _ => rfl) h3
  have h5 := tree8GetStep_tree8SetStep d 512 (fun _ => rfl) h4
  exact h5 t j i x hj

private theorem tree4_get_node_succ {α : Type} (val : Option α) (c0 c1 c2 c3 : Tree4 α) (i' : Nat) :
    (Tree4.node val c0 c1 c2 c3).get (i' + 1) =
      if Nat.land (i' + 1) 3 = 0 then c0.get (Nat.shiftRight (i' + 1) 2) else
      if Nat.land (i' + 1) 3 = 1 then c1.get (Nat.shiftRight (i' + 1) 2) else
      if Nat.land (i' + 1) 3 = 2 then c2.get (Nat.shiftRight (i' + 1) 2) else
        c3.get (Nat.shiftRight (i' + 1) 2) := by
  rw [show (Tree4.node val c0 c1 c2 c3).get (i' + 1) =
      match Nat.land (i' + 1) 3 with
      | 0 => c0.get (Nat.shiftRight (i' + 1) 2)
      | 1 => c1.get (Nat.shiftRight (i' + 1) 2)
      | 2 => c2.get (Nat.shiftRight (i' + 1) 2)
      | _ => c3.get (Nat.shiftRight (i' + 1) 2) from rfl]
  rcases nat_cases_4 (Nat.land (i' + 1) 3) (nat_land_3_lt (i' + 1)) with h | h | h | h <;>
    simp only [h, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem tree4_setAux_empty_succ {α : Type} (fuel j' : Nat) (x : α) :
    Tree4.empty.setAux (fuel + 1) (j' + 1) x =
      if Nat.land (j' + 1) 3 = 0 then .node none (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) .empty .empty .empty else
      if Nat.land (j' + 1) 3 = 1 then .node none .empty (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) .empty .empty else
      if Nat.land (j' + 1) 3 = 2 then .node none .empty .empty (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) .empty else
        .node none .empty .empty .empty (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) := by
  rw [show Tree4.empty.setAux (fuel + 1) (j' + 1) x =
      match Nat.land (j' + 1) 3 with
      | 0 => .node none (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) .empty .empty .empty
      | 1 => .node none .empty (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) .empty .empty
      | 2 => .node none .empty .empty (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) .empty
      | _ => .node none .empty .empty .empty (Tree4.empty.setAux fuel (Nat.shiftRight (j' + 1) 2) x) from rfl]
  rcases nat_cases_4 (Nat.land (j' + 1) 3) (nat_land_3_lt (j' + 1)) with h | h | h | h <;>
    simp only [h, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem tree4_setAux_node_succ {α : Type} (fuel : Nat) (val : Option α)
    (c0 c1 c2 c3 : Tree4 α) (j' : Nat) (x : α) :
    (Tree4.node val c0 c1 c2 c3).setAux (fuel + 1) (j' + 1) x =
      if Nat.land (j' + 1) 3 = 0 then .node val (c0.setAux fuel (Nat.shiftRight (j' + 1) 2) x) c1 c2 c3 else
      if Nat.land (j' + 1) 3 = 1 then .node val c0 (c1.setAux fuel (Nat.shiftRight (j' + 1) 2) x) c2 c3 else
      if Nat.land (j' + 1) 3 = 2 then .node val c0 c1 (c2.setAux fuel (Nat.shiftRight (j' + 1) 2) x) c3 else
        .node val c0 c1 c2 (c3.setAux fuel (Nat.shiftRight (j' + 1) 2) x) := by
  rw [show (Tree4.node val c0 c1 c2 c3).setAux (fuel + 1) (j' + 1) x =
      match Nat.land (j' + 1) 3 with
      | 0 => .node val (c0.setAux fuel (Nat.shiftRight (j' + 1) 2) x) c1 c2 c3
      | 1 => .node val c0 (c1.setAux fuel (Nat.shiftRight (j' + 1) 2) x) c2 c3
      | 2 => .node val c0 c1 (c2.setAux fuel (Nat.shiftRight (j' + 1) 2) x) c3
      | _ => .node val c0 c1 c2 (c3.setAux fuel (Nat.shiftRight (j' + 1) 2) x) from rfl]
  rcases nat_cases_4 (Nat.land (j' + 1) 3) (nat_land_3_lt (j' + 1)) with h | h | h | h <;>
    simp only [h, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem tree4_get_setAux {α : Type} :
    ∀ (fuel : Nat) (t : Tree4 α) (j i : Nat) (x : α), j < 4 ^ fuel →
      (t.setAux (fuel + 1) j x).get i = if i = j then some x else t.get i
  | 0, t, j, i, x, hj => by
    have hj0 : j = 0 := by have : 4 ^ 0 = 1 := rfl; omega
    subst hj0
    cases t with
    | empty =>
      cases i with
      | zero => rfl
      | succ i' =>
        unfold Tree4.setAux Tree4.get; dsimp only
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rcases Nat.land (i' + 1) 3 with _ | _ | _ | _ <;> rfl
    | node val c0 c1 c2 c3 =>
      cases i with
      | zero => rfl
      | succ i' =>
        unfold Tree4.setAux Tree4.get; dsimp only
        simp only [Nat.succ_ne_zero, ↓reduceIte]
  | fuel + 1, t, j, i, x, hj => by
    have hpow : 4 ^ (fuel + 1) = 4 ^ fuel * 4 := Nat.pow_succ 4 fuel
    have hj_div : Nat.shiftRight j 2 < 4 ^ fuel := by rw [nat_shiftRight_2_eq_div]; rw [hpow] at hj; omega
    cases t with
    | empty =>
      cases j with
      | zero =>
        cases i with
        | zero => rfl
        | succ i' =>
          unfold Tree4.setAux Tree4.get; dsimp only
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rcases Nat.land (i' + 1) 3 with _ | _ | _ | _ <;> rfl
      | succ j' =>
        cases i with
        | zero =>
          unfold Tree4.setAux; dsimp only
          have hne : (0 : Nat) ≠ j' + 1 := Nat.zero_ne_add_one j'
          simp only [hne, ↓reduceIte]
          rcases Nat.land (j' + 1) 3 with _ | _ | _ | _ <;> rfl
        | succ i' =>
          rw [tree4_setAux_empty_succ]
          have hli : Nat.land (i' + 1) 3 = (i' + 1) % 4 := by
            change (i' + 1) &&& 3 = (i' + 1) % 4
            rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hlj : Nat.land (j' + 1) 3 = (j' + 1) % 4 := by
            change (j' + 1) &&& 3 = (j' + 1) % 4
            rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          rcases nat_cases_4 (Nat.land (j' + 1) 3) (nat_land_3_lt (j' + 1)) with hm_j | hm_j | hm_j | hm_j <;>
          ( simp only [hm_j, Nat.reduceEqDiff, eq_self, ↓reduceIte]
            rw [tree4_get_node_succ]
            rcases nat_cases_4 (Nat.land (i' + 1) 3) (nat_land_3_lt (i' + 1)) with hm_i | hm_i | hm_i | hm_i <;>
            ( simp only [hm_i, Nat.reduceEqDiff, eq_self, ↓reduceIte]
              first
              | (have hne : i' ≠ j' := (by omega); simp [hne]; rfl)
              | (rw [tree4_get_setAux fuel .empty _ _ x hj_div,
                   nat_shiftRight_2_eq_div, nat_shiftRight_2_eq_div];
                 by_cases hdiv : (i' + 1) / 4 = (j' + 1) / 4
                 · have heq : i' = j' := by omega
                   simp [heq]
                 · have hne : i' ≠ j' := by omega
                   simp [hdiv, hne]; rfl) ) )
    | node val c0 c1 c2 c3 =>
      cases j with
      | zero =>
        cases i with
        | zero => rfl
        | succ i' =>
          unfold Tree4.setAux Tree4.get; dsimp only
          simp only [Nat.succ_ne_zero, ↓reduceIte]
      | succ j' =>
        cases i with
        | zero =>
          unfold Tree4.setAux; dsimp only
          have hne : (0 : Nat) ≠ j' + 1 := Nat.zero_ne_add_one j'
          simp only [hne, ↓reduceIte]
          rcases Nat.land (j' + 1) 3 with _ | _ | _ | _ <;> rfl
        | succ i' =>
          rw [tree4_setAux_node_succ]
          have hli : Nat.land (i' + 1) 3 = (i' + 1) % 4 := by
            change (i' + 1) &&& 3 = (i' + 1) % 4
            rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hlj : Nat.land (j' + 1) 3 = (j' + 1) % 4 := by
            change (j' + 1) &&& 3 = (j' + 1) % 4
            rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          rcases nat_cases_4 (Nat.land (j' + 1) 3) (nat_land_3_lt (j' + 1)) with hm_j | hm_j | hm_j | hm_j <;>
          ( simp only [hm_j, Nat.reduceEqDiff, eq_self, ↓reduceIte]
            rw [tree4_get_node_succ, tree4_get_node_succ]
            rcases nat_cases_4 (Nat.land (i' + 1) 3) (nat_land_3_lt (i' + 1)) with hm_i | hm_i | hm_i | hm_i <;>
            ( simp only [hm_i, Nat.reduceEqDiff, eq_self, ↓reduceIte]
              first
              | (have hne : i' ≠ j' := (by omega); simp [hne])
              | (rw [tree4_get_setAux fuel _ _ _ x hj_div,
                   nat_shiftRight_2_eq_div, nat_shiftRight_2_eq_div];
                 by_cases hdiv : (i' + 1) / 4 = (j' + 1) / 4
                 · have heq : i' = j' := by omega
                   simp [heq]
                 · have hne : i' ≠ j' := by omega
                   simp [hdiv, hne]) ) )

private theorem b16Get_eq (pre : Tree8 (Block16 SJet56)) (cur : Block16 SJet56) (curBi i : Nat) :
    b16Get pre cur curBi i =
      if Nat.shiftRight i 4 = curBi then block16Get cur i
      else block16Get (tree8GetDef block16ZeroJet pre (Nat.shiftRight i 4)) i := by
  unfold b16Get
  rw [bool_casesOn_beq]

private theorem sRule56B16K_eq (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (len : Nat) (t4 : Tree4 SJet56) (pre : Tree8 (Block16 SJet56))
    (cur : Block16 SJet56) (nd : NNode 6) (hok : pKidsOK len nd = true)
    (hinv : ∀ i, i < len → t4.get i = some (b16Get pre cur (Nat.shiftRight len 4) i)) :
    sRule56B16K invPosOnly lit7 box pre cur (Nat.shiftRight len 4) nd =
    sRule56 invPosOnly lit7 box t4 nd := by
  rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
  have hkids : ∀ k, (k < len) → t4.get k = some (b16Get pre cur (Nat.shiftRight len 4) k) := hinv
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | op'
  · exact congrArg (fun x => some (SJet56.const x)) (siPackQR56K_eq p0)
  · exact mkCoordS56K_eq box a
  · have ha : a < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.1
    have hb : b < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.2
    unfold sRule56B16K sRule56; dsimp only
    rw [hkids a ha, hkids b hb]
    exact congrArg some (sAddJet56K_eq _ _)
  · have ha : a < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.1
    have hb : b < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.2
    unfold sRule56B16K sRule56; dsimp only
    rw [hkids a ha, hkids b hb]
    exact congrArg some (sSubJet56K_eq _ _)
  · have ha : a < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.1
    have hb : b < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.2
    unfold sRule56B16K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 : Nat) = 4 from rfl,
      show Nat.ble 4 3 = false from rfl, show Nat.beq 4 4 = true from rfl, bool_rec_beq a b]
    by_cases hab : a = b
    · simp only [hab, beq_self_eq_true, ↓reduceIte, hkids b hb, sSqrJet56K_eq]
    · simp only [beq_iff_eq, hab, ↓reduceIte, hkids a ha, hkids b hb, sMulJetS56K_eq]
  · have ha : a < len := by
      unfold pKidsOK at hok; simp at hok; exact hok
    unfold sRule56B16K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 + 1 : Nat) = 5 from rfl,
      show Nat.ble 5 3 = false from rfl, show Nat.beq 5 4 = false from rfl,
      show Nat.beq 5 5 = true from rfl, hkids a ha]; exact sInvJet56K_eq invPosOnly box _
  · have ha : a < len := by
      unfold pKidsOK at hok; simp at hok; exact hok
    unfold sRule56B16K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 6 from rfl,
      show Nat.ble 6 3 = false from rfl, show Nat.beq 6 4 = false from rfl,
      show Nat.beq 6 5 = false from rfl, show Nat.beq 6 6 = true from rfl, hkids a ha]; exact sSqrtJet56K_eq box p0 p1 p2 p3 _
  · rfl
  · rfl
  · rfl
  · rfl
  · have ha : a < len := by
      unfold pKidsOK at hok; simp at hok; exact hok.1
    unfold sRule56B16K sRule56; dsimp only
    rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 11 from rfl,
      show Nat.ble 11 3 = false from rfl, show Nat.beq 11 4 = false from rfl,
      show Nat.beq 11 5 = false from rfl, show Nat.beq 11 6 = false from rfl,
      show Nat.beq 11 7 = false from rfl, show Nat.beq 11 11 = true from rfl, hkids a ha]; exact sAtanJet56K_eq box _
  · unfold sRule56B16K sRule56
    simp only [bool_casesOn_ble, bool_casesOn_beq]
    have h1 : ¬(op' + 12 ≤ 3) := by omega
    have h2 : op' + 12 ≠ 4 := by omega
    have h3 : op' + 12 ≠ 5 := by omega
    have h4 : op' + 12 ≠ 6 := by omega
    have h5 : op' + 12 ≠ 7 := by omega
    have h6 : op' + 12 ≠ 11 := by omega
    simp [h1, h2, h3, h4, h5, h6]

private theorem sFuseNodes56B16K_eq (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56) (box : SBox56) :
    ∀ (nodes : List (NNode 6)) (len : Nat) (t4 : Tree4 SJet56)
      (pre : Tree8 (Block16 SJet56)) (cur : Block16 SJet56) (last : Option SJet56),
      (∀ i, i < len → t4.get i = some (b16Get pre cur (Nat.shiftRight len 4) i)) →
      sFuseNodes56B16K invPosOnly lit7 box nodes len pre cur last =
      sFuseNodes56 invPosOnly lit7 box nodes len t4 last
  | [], _, _, _, _, _, _ => rfl
  | nd :: rest, len, t4, pre, cur, last, hinv => by
    unfold sFuseNodes56B16K sFuseNodes56
    rw [bool_casesOn_ble]
    by_cases hl : len ≤ 16383
    · have hl' : len < 16384 := by omega
      simp only [hl, hl', decide_true, Bool.true_and, ↓reduceIte]
      rw [bool_rec_ite, pKidsOKK_eq]
      cases hk : pKidsOK len nd with
      | false => simp
      | true =>
        simp only [↓reduceIte, sRule56B16K_eq invPosOnly lit7 box len t4 pre cur nd hk hinv]
        cases hR : sRule56 invPosOnly lit7 box t4 nd with
        | none => rfl
        | some R =>
          cases rest with
          | nil =>
            dsimp only
            have h0 : sFuseNodes56 invPosOnly lit7 box [] (len + 1) t4 (some R) = some R := rfl
            rw [h0]
          | cons nd2 rest2 =>
            dsimp only
            have hlen4 : len < 4 ^ 7 := by omega
            have hcurBi_lt : len / 16 < 4096 := by omega
            have hlen1 : Nat.add len (Nat.succ Nat.zero) = len + 1 := rfl
            rw [bool_rec_beq]
            have hland : Nat.land len 15 = len % 16 := nat_land_15_eq_mod len
            by_cases h15 : Nat.land len 15 = 15
            · have hmod : len % 16 = 15 := hland.symm.trans h15
              simp only [h15, ↓reduceIte, hlen1]
              apply sFuseNodes56B16K_eq
              intro i hi
              rw [tree4_get_setAux 7 t4 len i R hlen4]
              rw [b16Get_eq, nat_shiftRight_4_eq_div, nat_shiftRight_4_eq_div]
              have hdiv_next : (len + 1) / 16 = len / 16 + 1 := by omega
              have hi_div : i / 16 ≤ len / 16 := by omega
              have hne_next : ¬(i / 16 = (len + 1) / 16) := by omega
              simp only [hne_next, ↓reduceIte, nat_shiftRight_4_eq_div]
              rw [tree8GetDef_tree8Set5 block16ZeroJet pre (len / 16) (i / 16) (block16Set cur len R) hcurBi_lt]
              by_cases hidiv : i / 16 = len / 16
              · simp only [hidiv, ↓reduceIte]
                rw [block16Get_block16Set, nat_land_15_eq_mod, nat_land_15_eq_mod]
                by_cases himod : i % 16 = len % 16
                · have hieq : i = len := by omega
                  simp [hieq]
                · have hine : i ≠ len := by omega
                  simp only [himod, hine, ↓reduceIte]
                  have hi_lt : i < len := by omega
                  have hprev := hinv i hi_lt
                  rw [b16Get_eq, nat_shiftRight_4_eq_div, nat_shiftRight_4_eq_div] at hprev
                  simp only [hidiv, ↓reduceIte] at hprev
                  exact hprev
              · have hine : i ≠ len := by omega
                have hi_lt : i < len := by omega
                simp only [hidiv, hine, ↓reduceIte]
                have hprev := hinv i hi_lt
                rw [b16Get_eq, nat_shiftRight_4_eq_div, nat_shiftRight_4_eq_div] at hprev
                simp only [hidiv, ↓reduceIte] at hprev
                exact hprev
            · have hmod : len % 16 ≠ 15 := fun hm => h15 (hland.trans hm)
              simp only [h15, ↓reduceIte, hlen1]
              apply sFuseNodes56B16K_eq
              intro i hi
              rw [tree4_get_setAux 7 t4 len i R hlen4]
              rw [b16Get_eq, nat_shiftRight_4_eq_div, nat_shiftRight_4_eq_div]
              have hdiv_next : (len + 1) / 16 = len / 16 := by omega
              rw [hdiv_next]
              by_cases hidiv : i / 16 = len / 16
              · simp only [hidiv, ↓reduceIte]
                rw [block16Get_block16Set, nat_land_15_eq_mod, nat_land_15_eq_mod]
                by_cases himod : i % 16 = len % 16
                · have hieq : i = len := by omega
                  simp [hieq]
                · have hine : i ≠ len := by omega
                  simp only [himod, hine, ↓reduceIte]
                  have hi_lt : i < len := by omega
                  have hprev := hinv i hi_lt
                  rw [b16Get_eq, nat_shiftRight_4_eq_div, nat_shiftRight_4_eq_div] at hprev
                  simp only [hidiv, ↓reduceIte] at hprev
                  exact hprev
              · have hine : i ≠ len := by omega
                have hi_lt : i < len := by omega
                simp only [hidiv, hine, ↓reduceIte]
                have hprev := hinv i hi_lt
                rw [b16Get_eq, nat_shiftRight_4_eq_div, nat_shiftRight_4_eq_div] at hprev
                simp only [hidiv, ↓reduceIte] at hprev
                exact hprev
    · have hl' : ¬(len < 16384) := by omega
      simp [hl, hl']

theorem sEvalRoot56_eq (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (nodes : List (NNode 6)) :
    sEvalRoot56 invPosOnly lit7 box nodes = sEvalRoot56Spec invPosOnly lit7 box nodes :=
  sFuseNodes56B16K_eq invPosOnly lit7 box nodes 0 .empty .empty block16ZeroJet none (fun _ h => absurd h (by omega))

theorem mkSBox56_eq (b : CBox6) : mkSBox56 b = mkSBox56Spec b := by
  unfold mkSBox56 mkSBox56K mkSBox56Spec
  have hble : ∀ w : Nat, Nat.ble 1 w = decide (0 < w) := fun w => by cases w <;> rfl
  simp only [packQRUpNat56K_eq, siPackQR56K_eq, hble]

theorem sCheckConcave56_eq (box : SBox56) (root : SJet56) (dim : Fin 6) :
    sCheckConcave56 box root dim = sCheckConcave56Spec box root dim := by
  have hsi : ∀ I : SI, siNonPosK I = siNonPos I := fun I => by cases I <;> rfl
  rcases dim with ⟨d, hd⟩
  rcases box with ⟨_, _, ⟨a0, a1, a2, a3, a4, a5⟩⟩
  unfold sCheckConcave56 sCheckConcave56K sCheckConcave56Spec
  dsimp only
  simp only [bool_casesOn_ble, bool_casesOn_beq]
  rcases d with _ | _ | _ | _ | _ | _ | d'
  · cases a0 <;> cases root <;> simp [hsi]
  · cases a1 <;> cases root <;> simp [hsi]
  · cases a2 <;> cases root <;> simp [hsi]
  · cases a3
    · simp
    · cases root with
      | const _ | lin _ _ => simp
      | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> simp [hsi]
  · cases a4
    · simp
    · cases root with
      | const _ | lin _ _ => simp
      | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> simp [hsi]
  · cases a5
    · simp
    · cases root with
      | const _ | lin _ _ => simp
      | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> simp [hsi]
  · omega

end Kepler.Nli.Engines.LpCompact
