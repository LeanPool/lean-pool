/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreNatLeafEq — Zero-Mathlib Soundness Bridge for `FlatCoreNatLeaf`.

Proves pure `Nat`/`Int` soundness implications connecting the fast pure-`Nat` leaf evaluators
in `FlatCoreNatLeaf` (`sCheckQuadCert56`, `sCheckDualChol56`, `sCheckMonoDir56`) to the
existing `FlatCore` / `FlatCoreV2` specifications:
1. `mkSBox56_matches_mkFlatBox56`: exact `w`/`a` agreement under `boxValidB b.lo b.hi = true`.
2. `sCheckQuadCert56_imp`: `sCheckQuadCert56 (mkSBox56 b) root = true` implies
   `pCheckQuadCert56 (mkFlatBox56 b) (sJetToFlatJet6 root) = true`.
3. `sCheckDualChol56_imp`: `sCheckDualChol56 (mkSBox56 b) root lam = true` implies
   `∃ L D y, verifyDualCholWitness56 (mkFlatBox56 b) (sJetToFlatJet6 root) lam L D y = true`.
4. `sCheckMonoDir56_spec`: exact sign bound on `siToFQI ((sPB56 box root).get dim)`.

STRICT ZERO-MATHLIB MODULE (pure `Init`).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCore
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2TwinEq

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrRad boxValidB)


/-! ## 1. `SN` / `SI` Semantics & Pure `Nat`/`Int` Homomorphisms -/

/-- Interpret a signed natural encoding as an integer. -/
def snToInt : SN → Int
  | .pos n => (n : Int)
  | .neg n => -(n : Int)

/-- The fixed-point interval's lower endpoint is at most its upper endpoint. -/
def siValid : SI → Prop
  | .zero => True
  | .pos a b => a ≤ b
  | .neg a b => b ≤ a
  | .mix _ _ => True

/-- The structured box and flat arithmetic inputs agree on centers, widths and active
coordinates. -/
structure SBoxMatchesFlat (s : SBox56) (f : FlatBox56) : Prop where
  w0 : (s.w.w0 : Int) = f.w0
  w1 : (s.w.w1 : Int) = f.w1
  w2 : (s.w.w2 : Int) = f.w2
  w3 : (s.w.w3 : Int) = f.w3
  w4 : (s.w.w4 : Int) = f.w4
  w5 : (s.w.w5 : Int) = f.w5
  a0 : s.a.a0 = f.a0
  a1 : s.a.a1 = f.a1
  a2 : s.a.a2 = f.a2
  a3 : s.a.a3 = f.a3
  a4 : s.a.a4 = f.a4
  a5 : s.a.a5 = f.a5
  hw0 : s.a.a0 = true → 0 < s.w.w0
  hw1 : s.a.a1 = true → 0 < s.w.w1
  hw2 : s.a.a2 = true → 0 < s.w.w2
  hw3 : s.a.a3 = true → 0 < s.w.w3
  hw4 : s.a.a4 = true → 0 < s.w.w4
  hw5 : s.a.a5 = true → 0 < s.w.w5

/-- Read the gradient from the interval jet, using zero when no gradient is stored. -/
def sJetG (root : SJet56) : SVec6 :=
  SJet56.casesOn root (fun _ => sVecZeroN) (fun _ g => g) (fun _ g _ => g)

/-- Read the Hessian from a second-order jet, using zero at lower orders. -/
def sJetE (root : SJet56) : SHess6 :=
  SJet56.casesOn root (fun _ => sHessZero) (fun _ _ => sHessZero) (fun _ _ e => e)

/-- All stored first-derivative intervals in the active coordinates are valid. -/
def sJetValidG (a : SBoxA) (root : SJet56) : Prop :=
  let g := sJetG root
  (a.a0 = true → siValid g.p0) ∧
  (a.a1 = true → siValid g.p1) ∧
  (a.a2 = true → siValid g.p2) ∧
  (a.a3 = true → siValid g.p3) ∧
  (a.a4 = true → siValid g.p4) ∧
  (a.a5 = true → siValid g.p5)

/-- All stored second-derivative intervals in the active coordinates are valid. -/
def sJetValidE (a : SBoxA) (root : SJet56) : Prop :=
  let e := sJetE root
  let r3 := e.r3.getD sRow3Zero
  let r4 := e.r4.getD sRow4Zero
  let r5 := e.r5.getD sRow5Zero
  (a.a1 = true → a.a0 = true → siValid e.r012.e10) ∧
  (a.a2 = true → a.a0 = true → siValid e.r012.e20) ∧
  (a.a2 = true → a.a1 = true → siValid e.r012.e21) ∧
  (a.a3 = true → a.a0 = true → siValid r3.e30) ∧
  (a.a3 = true → a.a1 = true → siValid r3.e31) ∧
  (a.a3 = true → a.a2 = true → siValid r3.e32) ∧
  (a.a4 = true → a.a0 = true → siValid r4.e40) ∧
  (a.a4 = true → a.a1 = true → siValid r4.e41) ∧
  (a.a4 = true → a.a2 = true → siValid r4.e42) ∧
  (a.a4 = true → a.a3 = true → siValid r4.e43) ∧
  (a.a5 = true → a.a0 = true → siValid r5.e50) ∧
  (a.a5 = true → a.a1 = true → siValid r5.e51) ∧
  (a.a5 = true → a.a2 = true → siValid r5.e52) ∧
  (a.a5 = true → a.a3 = true → siValid r5.e53) ∧
  (a.a5 = true → a.a4 = true → siValid r5.e54)

theorem nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  simpa [Nat.ble_eq] using h

private theorem nat_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬(a ≤ b) := by intro hle; have h2 : Nat.ble a b = true := by simpa [Nat.ble_eq] using hle
                           rw [h2] at h; cases h
  omega

private theorem nat_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

theorem nat_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b :=
  Nat.ne_of_beq_eq_false h

private theorem nat_zero_eq : Nat.zero = 0 := rfl
private theorem nat_one_eq : Nat.succ Nat.zero = 1 := rfl

theorem snToInt_zero : snToInt snZero = 0 := rfl

theorem snToInt_add (x y : SN) : snToInt (snAdd x y) = snToInt x + snToInt y := by
  cases x with
  | pos a =>
    cases y with
    | pos b => simp [snAdd, snToInt]
    | neg b =>
      unfold snAdd; dsimp only
      cases h : Nat.ble b a
      · have h' := nat_ble_false h; simp [snToInt]; omega
      · have h' := nat_ble_true h; simp [snToInt]; omega
  | neg a =>
    cases y with
    | pos b =>
      unfold snAdd; dsimp only
      cases h : Nat.ble a b
      · have h' := nat_ble_false h; simp [snToInt]; omega
      · have h' := nat_ble_true h; simp [snToInt]; omega
    | neg b => simp [snAdd, snToInt]; omega

theorem snToInt_sub (x y : SN) : snToInt (snSub x y) = snToInt x - snToInt y := by
  cases x with
  | pos a =>
    cases y with
    | pos b =>
      unfold snSub; dsimp only
      cases h : Nat.ble b a
      · have h' := nat_ble_false h; simp [snToInt]; omega
      · have h' := nat_ble_true h; simp [snToInt]; omega
    | neg b => simp [snSub, snToInt]
  | neg a =>
    cases y with
    | pos b => simp [snSub, snToInt]; omega
    | neg b =>
      unfold snSub; dsimp only
      cases h : Nat.ble a b
      · have h' := nat_ble_false h; simp [snToInt]; omega
      · have h' := nat_ble_true h; simp [snToInt]; omega

theorem snToInt_mul (x y : SN) : snToInt (snMul x y) = snToInt x * snToInt y := by
  cases x <;> cases y <;> simp [snMul, snToInt, Int.mul_neg, Int.neg_mul]

theorem snToInt_mulNat (x : SN) (k : Nat) :
    snToInt (snMulNat x k) = snToInt x * (k : Int) := by
  cases x <;> simp [snMulNat, snToInt, Int.neg_mul]

private theorem snAbs_sq (x : SN) :
    ((Nat.mul (snAbs x) (snAbs x) : Nat) : Int) = snToInt x * snToInt x := by
  cases x <;> simp [snAbs, snToInt, Int.neg_mul, Int.mul_neg]

theorem snToInt_subPos (a b : SN) :
    (snSubPos a b : Int) = max 0 (snToInt a - snToInt b) := by
  unfold snSubPos
  have h := snToInt_sub a b
  cases hs : snSub a b with
  | pos n => rw [hs] at h; change (n : Int) = snToInt a - snToInt b at h; dsimp only; omega
  | neg n => rw [hs] at h; change -(n : Int) = snToInt a - snToInt b at h; dsimp only; rw [nat_zero_eq]; omega

theorem snToInt_bracketRes (t lo hi : SN) :
    (snBracketRes t lo hi : Int) = max 0 (max (snToInt t - snToInt lo) (snToInt hi - snToInt t)) := by
  unfold snBracketRes
  have h1 := snToInt_subPos t lo
  have h2 := snToInt_subPos hi t
  dsimp only
  cases h : Nat.ble (snSubPos t lo) (snSubPos hi t)
  · have h' := nat_ble_false h; dsimp only; omega
  · have h' := nat_ble_true h; dsimp only; omega

theorem snNatCeilDiv_eq (a b : Nat) (hb : 0 < b) :
    (snNatCeilDiv a b : Int) = fCeilDiv (a : Int) (b : Int) := by
  unfold snNatCeilDiv fCeilDiv
  cases a with
  | zero =>
    have h0 : Nat.beq 0 0 = true := rfl
    rw [h0]; dsimp only
    have hlt : ((0 : Int) + (b : Int) - 1) < (b : Int) := by omega
    have hnn : (0 : Int) ≤ (0 : Int) + (b : Int) - 1 := by omega
    exact (Int.ediv_eq_zero_of_lt hnn hlt).symm
  | succ a' =>
    have hne : Nat.beq (a' + 1) 0 = false := rfl
    rw [hne]; dsimp only
    have h1 : Nat.add (Nat.sub (a' + 1) 1) b = a' + b := rfl
    rw [h1]
    have h2 : (((a' + 1 : Nat) : Int) + (b : Int) - 1) = ((a' + b : Nat) : Int) := by omega
    rw [h2]; rfl

private theorem nat_land_mask28 (a : Nat) : Nat.land a 268435455 = a % 268435456 := by
  change a &&& 268435455 = a % 268435456
  rw [show (268435455 : Nat) = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_land_mask56 (a : Nat) :
    Nat.land a 72057594037927935 = a % 72057594037927936 := by
  change a &&& 72057594037927935 = a % 72057594037927936
  rw [show (72057594037927935 : Nat) = 2 ^ 56 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_shr1 (a : Nat) : Nat.shiftRight a 1 = a / 2 := by
  change a >>> 1 = a / 2; rw [Nat.shiftRight_eq_div_pow]

private theorem nat_shr28 (a : Nat) : Nat.shiftRight a 28 = a / 268435456 := by
  change a >>> 28 = a / 268435456; rw [Nat.shiftRight_eq_div_pow]

private theorem nat_shr56 (a : Nat) : Nat.shiftRight a 56 = a / 72057594037927936 := by
  change a >>> 56 = a / 72057594037927936; rw [Nat.shiftRight_eq_div_pow]

private theorem nat_shr113 (a : Nat) :
    Nat.shiftRight a 113 = a / 10384593717069655257060992658440192 := by
  change a >>> 113 = a / 10384593717069655257060992658440192
  rw [Nat.shiftRight_eq_div_pow]

theorem snNatCeilShift56_eq (a : Nat) :
    (snNatCeilShift56 a : Int) = fCeilDiv (a : Int) pS56 := by
  unfold snNatCeilShift56 fCeilDiv pS56
  cases a with
  | zero => rfl
  | succ a' =>
    have hne : Nat.beq (a' + 1) 0 = false := rfl
    rw [hne]; dsimp only
    rw [show Nat.sub (a' + 1) 1 = a' from rfl, nat_shr56]
    change (((a' / 72057594037927936 + 1 : Nat) : Int)) =
      (((a' + 1 : Nat) : Int) + 72057594037927936 - 1).ediv 72057594037927936
    have h2 : (((a' + 1 : Nat) : Int) + 72057594037927936 - 1) =
        ((a' + 72057594037927936 : Nat) : Int) := by omega
    rw [h2]
    change ((a' / 72057594037927936 + 1 : Nat) : Int) =
      (((a' + 72057594037927936) / 72057594037927936 : Nat) : Int)
    omega

theorem snNatCeilShift113_eq (a : Nat) :
    (snNatCeilShift113 a : Int) = fCeilDiv (a : Int) cholTwoPS2At56 := by
  unfold snNatCeilShift113 fCeilDiv cholTwoPS2At56
  cases a with
  | zero => rfl
  | succ a' =>
    have hne : Nat.beq (a' + 1) 0 = false := rfl
    rw [hne]; dsimp only
    rw [show Nat.sub (a' + 1) 1 = a' from rfl, nat_shr113]
    have hD : (0 : Nat) < 10384593717069655257060992658440192 := by decide
    have hadd : (a' + 10384593717069655257060992658440192) / 10384593717069655257060992658440192 =
        a' / 10384593717069655257060992658440192 + 1 := Nat.add_div_right a' hD
    have h2 : (((a' + 1 : Nat) : Int) + 10384593717069655257060992658440192 - 1) =
        ((a' + 10384593717069655257060992658440192 : Nat) : Int) := by omega
    rw [h2]
    change ((a' / 10384593717069655257060992658440192 + 1 : Nat) : Int) =
      (((a' + 10384593717069655257060992658440192) / 10384593717069655257060992658440192 : Nat) : Int)
    rw [hadd]

private theorem int_ediv_unique {x d q r : Int} (hd : 0 < d) (h : x = d * q + r)
    (hr0 : 0 ≤ r) (hr1 : r < d) : Int.ediv x d = q := by
  have h1 : d * Int.ediv x d + Int.emod x d = x := Int.mul_ediv_add_emod x d
  have h2 : 0 ≤ Int.emod x d := Int.emod_nonneg x (by omega : d ≠ 0)
  have h3 : Int.emod x d < d := Int.emod_lt_of_pos x hd
  have hmul : d * (Int.ediv x d - q) = r - Int.emod x d := by
    rw [Int.mul_sub]; omega
  by_cases hlt : Int.ediv x d < q
  · have : d * (Int.ediv x d - q) ≤ -d := by
      have : Int.ediv x d - q ≤ -1 := by omega
      have hle := Int.mul_le_mul_of_nonneg_left this (by omega : (0 : Int) ≤ d)
      omega
    omega
  · by_cases hgt : q < Int.ediv x d
    · have : d ≤ d * (Int.ediv x d - q) := by
        have : 1 ≤ Int.ediv x d - q := by omega
        have hle := Int.mul_le_mul_of_nonneg_left this (by omega : (0 : Int) ≤ d)
        omega
      omega
    · omega

private theorem nat_div_add_sub_one (a d : Nat) (hd : 0 < d) :
    (a + d - 1) / d = if a % d = 0 then a / d else a / d + 1 := by
  have hmod := Nat.div_add_mod a d
  have hrm := Nat.mod_lt a hd
  split
  · rename_i hr
    have h1 : a + d - 1 = d * (a / d) + (d - 1) := by omega
    have h2 : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, Nat.mul_add_div hd, h2]; omega
  · rename_i hr
    have h1 : a + d - 1 = d * (a / d + 1) + (a % d - 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : (a % d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, Nat.mul_add_div hd, h2]

private theorem int_neg_ediv_neg_nat (a d : Nat) (hd : 0 < d) :
    -Int.ediv (-(a : Int)) (d : Int) = ((a + d - 1) / d : Nat) := by
  have hmod := Nat.div_add_mod a d
  have hrm := Nat.mod_lt a hd
  have hmulI : ((d : Int) * ((a / d : Nat) : Int)) = ((d * (a / d) : Nat) : Int) :=
    (Int.natCast_mul d (a / d)).symm
  rw [nat_div_add_sub_one a d hd]
  by_cases hr : a % d = 0
  · simp only [hr, ↓reduceIte]
    have hneg : -(a : Int) = (d : Int) * (-((a / d : Nat) : Int)) + 0 := by
      rw [Int.mul_neg, hmulI]; omega
    have hed := int_ediv_unique (by omega : (0 : Int) < d) hneg (by omega) (by omega)
    rw [hed]; omega
  · simp only [hr, ↓reduceIte]
    have hmulS : ((d : Int) * ((a / d + 1 : Nat) : Int)) = ((d * (a / d) + d : Nat) : Int) := by
      rw [← Int.natCast_mul, Nat.mul_add, Nat.mul_one]
    have hneg : -(a : Int) = (d : Int) * (-((a / d + 1 : Nat) : Int)) + ((d - a % d : Nat) : Int) := by
      rw [Int.mul_neg, hmulS]; omega
    have hed := int_ediv_unique (by omega : (0 : Int) < d) hneg (by omega) (by omega)
    rw [hed]; omega

private theorem snNatCeilShift113_neg_eq (a : Nat) :
    (snNatCeilShift113 a : Int) = -pFloorDiv (-(a : Int)) cholTwoPS2At56 := by
  unfold pFloorDiv
  rw [snNatCeilShift113_eq]
  have hd : 0 < 10384593717069655257060992658440192 := by decide
  have h1 := int_neg_ediv_neg_nat a 10384593717069655257060992658440192 hd
  unfold fCeilDiv cholTwoPS2At56
  have h2 : (a : Int) + 10384593717069655257060992658440192 - 1 =
      ((a + 10384593717069655257060992658440192 - 1 : Nat) : Int) := by omega
  rw [h2]
  change (((a + 10384593717069655257060992658440192 - 1) / 10384593717069655257060992658440192 : Nat) : Int) = _
  exact h1.symm

private theorem int_floor_ceil_nat (a d : Nat) (hd : 0 < d) :
    (if a % d = 0 then ((a / d : Nat) : Int) else ((a / d + 1 : Nat) : Int)) = fCeilDiv (a : Int) (d : Int) ∧
    (if a % d = 0 then -((a / d : Nat) : Int) else -((a / d + 1 : Nat) : Int)) = Int.ediv (-(a : Int)) (d : Int) ∧
    -((a / d : Nat) : Int) = fCeilDiv (-(a : Int)) (d : Int) := by
  have hmod := Nat.div_add_mod a d
  have hrm := Nat.mod_lt a hd
  have hmulI : ((d : Int) * ((a / d : Nat) : Int)) = ((d * (a / d) : Nat) : Int) :=
    (Int.natCast_mul d (a / d)).symm
  have h1 := int_neg_ediv_neg_nat a d hd
  have hceil_pos : fCeilDiv (a : Int) (d : Int) = (((a + d - 1) / d : Nat) : Int) := by
    unfold fCeilDiv
    have h2 : (a : Int) + (d : Int) - 1 = ((a + d - 1 : Nat) : Int) := by omega
    rw [h2]; rfl
  have hneg_div : Int.ediv (-(a : Int)) (d : Int) = -(((a + d - 1) / d : Nat) : Int) := by omega
  have hnat_eq := nat_div_add_sub_one a d hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hceil_pos, hnat_eq]; split <;> rfl
  · rw [hneg_div, hnat_eq]; split <;> rfl
  · unfold fCeilDiv
    have hrep : -(a : Int) + (d : Int) - 1 = (d : Int) * (-((a / d : Nat) : Int)) + ((d - 1 - a % d : Nat) : Int) := by
      rw [Int.mul_neg, hmulI]; omega
    exact (int_ediv_unique (by omega : (0 : Int) < d) hrep (by omega) (by omega)).symm

theorem snFloorCeil28_eq (x : SN) :
    snToInt (snFloorCeil28 x).1 = pFloorDiv (snToInt x) cholSL56 ∧
    snToInt (snFloorCeil28 x).2 = fCeilDiv (snToInt x) cholSL56 := by
  have hd : 0 < 268435456 := by decide
  cases x with
  | pos a =>
    unfold snFloorCeil28 pFloorDiv cholSL56
    dsimp only [snToInt]
    rw [nat_shr28, nat_land_mask28]
    obtain ⟨hc, _, _⟩ := int_floor_ceil_nat a 268435456 hd
    cases h : Nat.beq (a % 268435456) 0
    · have h' := nat_beq_false h
      exact ⟨rfl, by simpa [h'] using hc⟩
    · have h' := nat_beq_true h
      exact ⟨rfl, by simpa [h'] using hc⟩
  | neg a =>
    unfold snFloorCeil28 pFloorDiv cholSL56
    dsimp only [snToInt]
    rw [nat_shr28, nat_land_mask28]
    obtain ⟨_, hf, hc⟩ := int_floor_ceil_nat a 268435456 hd
    cases h : Nat.beq (a % 268435456) 0
    · have h' := nat_beq_false h
      exact ⟨by simpa [h'] using hf, hc⟩
    · have h' := nat_beq_true h
      exact ⟨by simpa [h'] using hf, hc⟩

theorem snFloorCeil56_eq (x : SN) :
    snToInt (snFloorCeil56 x).1 = pFloorDiv (snToInt x) pS56 ∧
    snToInt (snFloorCeil56 x).2 = fCeilDiv (snToInt x) pS56 := by
  have hd : 0 < 72057594037927936 := by decide
  cases x with
  | pos a =>
    unfold snFloorCeil56 pFloorDiv pS56
    dsimp only [snToInt]
    rw [nat_shr56, nat_land_mask56]
    obtain ⟨hc, _, _⟩ := int_floor_ceil_nat a 72057594037927936 hd
    cases h : Nat.beq (a % 72057594037927936) 0
    · have h' := nat_beq_false h
      exact ⟨rfl, by simpa [h'] using hc⟩
    · have h' := nat_beq_true h
      exact ⟨rfl, by simpa [h'] using hc⟩
  | neg a =>
    unfold snFloorCeil56 pFloorDiv pS56
    dsimp only [snToInt]
    rw [nat_shr56, nat_land_mask56]
    obtain ⟨_, hf, hc⟩ := int_floor_ceil_nat a 72057594037927936 hd
    cases h : Nat.beq (a % 72057594037927936) 0
    · have h' := nat_beq_false h
      exact ⟨by simpa [h'] using hf, hc⟩
    · have h' := nat_beq_true h
      exact ⟨by simpa [h'] using hf, hc⟩

theorem siLoSN_eq (I : SI) : snToInt (siLoSN I) = (siToFQI I).lo := by
  cases I <;> rfl

theorem int_negOfNat_eq (n : Nat) : Int.negOfNat n = -(n : Int) := by
  cases n <;> rfl

private theorem siAbsK_int_eq (I : SI) : (siAbsK I : Int) = fIabs (siToFQI I) := by
  cases I with
  | zero => rfl
  | pos a b =>
    unfold siAbsK fIabs siToFQI
    simp only [Int.ofNat_eq_natCast]
    split <;> omega
  | neg a b =>
    unfold siAbsK fIabs siToFQI
    simp only [int_negOfNat_eq]
    split <;> omega
  | mix a b =>
    unfold siAbsK fIabs siToFQI
    simp only [Int.ofNat_eq_natCast, int_negOfNat_eq]
    cases h : Nat.ble a b
    · have h' := nat_ble_false h
      dsimp only; split <;> omega
    · have h' := nat_ble_true h
      dsimp only; split <;> omega

theorem siMidRad_eq (I : SI) (h : siValid I) :
    snToInt (siMidRad I).1 = pFloorDiv ((siToFQI I).lo + (siToFQI I).hi) 2 ∧
    ((siMidRad I).2 : Int) =
      max (pFloorDiv ((siToFQI I).lo + (siToFQI I).hi) 2 - (siToFQI I).lo)
          ((siToFQI I).hi - pFloorDiv ((siToFQI I).lo + (siToFQI I).hi) 2) := by
  have hed2 : ∀ z : Int, Int.ediv z 2 = z / 2 := fun _ => rfl
  have hadd : ∀ x y : Nat, Nat.add x y = x + y := fun _ _ => rfl
  have hsub : ∀ x y : Nat, Nat.sub x y = x - y := fun _ _ => rfl
  cases I with
  | zero => exact ⟨rfl, rfl⟩
  | pos a b =>
    dsimp [siValid] at h
    unfold siMidRad pFloorDiv siToFQI; dsimp only
    simp only [nat_shr1, snToInt, hed2, hadd, hsub, nat_zero_eq, Int.ofNat_eq_natCast]
    constructor <;> omega
  | neg a b =>
    dsimp [siValid] at h
    unfold siMidRad pFloorDiv siToFQI; dsimp only
    simp only [nat_shr1, snToInt, hed2, hadd, hsub, nat_zero_eq, int_negOfNat_eq]
    constructor <;> omega
  | mix a b =>
    unfold siMidRad pFloorDiv siToFQI; dsimp only
    cases hle : Nat.ble a b
    · have h' := nat_ble_false hle
      dsimp only; simp only [nat_shr1, snToInt, hed2, hadd, hsub, nat_zero_eq, Int.ofNat_eq_natCast, int_negOfNat_eq]
      constructor <;> omega
    · have h' := nat_ble_true hle
      dsimp only; simp only [nat_shr1, snToInt, hed2, hadd, hsub, nat_zero_eq, Int.ofNat_eq_natCast, int_negOfNat_eq]
      constructor <;> omega

theorem snToPosNat?_pos {x : SN} {d : Nat} (h : snToPosNat? x = some d) : 0 < d := by
  cases x with
  | neg _ => cases h
  | pos n =>
    unfold snToPosNat? at h; dsimp only at h
    cases h0 : Nat.beq n 0
    · rw [h0] at h; dsimp only at h; injection h with hd; subst hd
      have hne := nat_beq_false h0; omega
    · rw [h0] at h; cases h

theorem finRange6_eq : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide

theorem foldl_fin6 (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc i => acc + f i) 0 =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [finRange6_eq]; dsimp only [List.foldl]; omega

private theorem foldl_fin6_skip (p : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc i => if p i then acc else acc + f i) 0 =
      (if p 0 then 0 else f 0) + (if p 1 then 0 else f 1) + (if p 2 then 0 else f 2) +
      (if p 3 then 0 else f 3) + (if p 4 then 0 else f 4) + (if p 5 then 0 else f 5) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> cases p 4 <;> cases p 5 <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem foldl_fin6_keep (p : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc i => if p i then acc + f i else acc) 0 =
      (if p 0 then f 0 else 0) + (if p 1 then f 1 else 0) + (if p 2 then f 2 else 0) +
      (if p 3 then f 3 else 0) + (if p 4 then f 4 else 0) + (if p 5 then f 5 else 0) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> cases p 4 <;> cases p 5 <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-! ## 2. `mkSBox56` ↔ `mkFlatBox56` Correspondence -/

private theorem qrRad_n_nonneg {lo hi : QR} (h : lo.le hi = true) : 0 ≤ (qrRad lo hi).n := by
  unfold QR.le at h
  have hle : lo.n * ((hi.d : Int) + 1) ≤ hi.n * ((lo.d : Int) + 1) := by simpa using h
  unfold qrRad
  cases hdeq : (lo.d == hi.d)
  · simp only [Bool.false_eq_true, ↓reduceIte, QR.sub, QR.mul, OxI.dHalf]
    omega
  · have hd : lo.d = hi.d := by simpa using hdeq
    simp only [↓reduceIte]
    rw [hd] at hle
    have hpos : (0 : Int) < (hi.d : Int) + 1 := by omega
    have hdiff : (0 : Int) ≤ (hi.n - lo.n) * ((hi.d : Int) + 1) := by
      rw [Int.sub_mul]; omega
    by_cases hge : 0 ≤ hi.n - lo.n
    · exact hge
    · have hneg : hi.n - lo.n ≤ -1 := by omega
      have hmul : (hi.n - lo.n) * ((hi.d : Int) + 1) ≤ -((hi.d : Int) + 1) := by
        have := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ (hi.d : Int) + 1)
        omega
      omega

private theorem nat_shiftLeft_eq_mul_pow (a k : Nat) : Nat.shiftLeft a k = a * 2 ^ k :=
  Nat.shiftLeft_eq a k

private theorem packQRUpNat56_pos0 (n' : Nat) :
    packQRUpNat56 ⟨Int.ofNat (Nat.succ n'), 0⟩ = Nat.succ n' * 2 ^ 56 := by
  unfold packQRUpNat56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRUpNat56_posS (n' d' : Nat) :
    packQRUpNat56 ⟨Int.ofNat (Nat.succ n'), Nat.succ d'⟩ =
      natCeilDiv (Nat.succ n' * 2 ^ 56) (Nat.succ d' + 1) := by
  unfold packQRUpNat56; simp only [nat_shiftLeft_eq_mul_pow]

private theorem packQRUpNat56_int_eq (q : QR) (hq : 0 ≤ q.n) :
    (packQRUpNat56 q : Int) = fPackQRUp56 q := by
  rcases q with ⟨qn, qd⟩
  dsimp only at hq
  cases qn with
  | negSucc _ => omega
  | ofNat n =>
    cases n with
    | zero =>
      unfold packQRUpNat56 fPackQRUp56 pS56
      change (0 : Int) = -(-(0 * 72057594037927936 : Int)).ediv ((qd : Int) + 1)
      have hz : -(0 * 72057594037927936 : Int) = 0 := rfl
      have hze : Int.ediv 0 ((qd : Int) + 1) = 0 := Int.zero_ediv _
      rw [hz, hze]; rfl
    | succ n' =>
      have hD : 0 < qd + 1 := Nat.succ_pos _
      have h1 := int_neg_ediv_neg_nat ((n' + 1) * 2 ^ 56) (qd + 1) hD
      have hcast : (Int.ofNat (n' + 1) * 72057594037927936) = (((n' + 1) * 2 ^ 56 : Nat) : Int) := by
        change (((n' + 1 : Nat) : Int) * ((2 ^ 56 : Nat) : Int)) = _
        rw [← Int.natCast_mul]
      have hden : ((qd : Int) + 1) = ((qd + 1 : Nat) : Int) := by omega
      cases qd with
      | zero =>
        rw [packQRUpNat56_pos0]
        unfold fPackQRUp56 pS56; dsimp only
        rw [hcast, hden, h1]
        simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.div_one]
      | succ d' =>
        rw [packQRUpNat56_posS]
        unfold fPackQRUp56 pS56 natCeilDiv; dsimp only
        rw [hcast, hden, h1]

theorem mkSBox56_matches_mkFlatBox56 {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    SBoxMatchesFlat (mkSBox56 b) (mkFlatBox56 b) := by
  rw [mkSBox56_eq]
  have hall : ∀ i : Fin 6, 0 ≤ (qrRad (b.lo i) (b.hi i)).n := fun i =>
    qrRad_n_nonneg (List.all_eq_true.mp hv i (List.mem_finRange i))
  have hw0 := packQRUpNat56_int_eq _ (hall 0)
  have hw1 := packQRUpNat56_int_eq _ (hall 1)
  have hw2 := packQRUpNat56_int_eq _ (hall 2)
  have hw3 := packQRUpNat56_int_eq _ (hall 3)
  have hw4 := packQRUpNat56_int_eq _ (hall 4)
  have hw5 := packQRUpNat56_int_eq _ (hall 5)
  have ha : ∀ (n : Nat) (z : Int), (n : Int) = z → decide (0 < n) = decide (0 < z) := by
    intro n z h; subst h; by_cases hn : 0 < n <;> simp [hn]
  have hlt : ∀ (n : Nat), decide (0 < n) = true → 0 < n := fun n h => by simpa using h
  exact ⟨hw0, hw1, hw2, hw3, hw4, hw5,
    ha _ _ hw0, ha _ _ hw1, ha _ _ hw2, ha _ _ hw3, ha _ _ hw4, ha _ _ hw5,
    hlt _, hlt _, hlt _, hlt _, hlt _, hlt _⟩

private theorem nat_shl56 (a : Nat) : Nat.shiftLeft a 56 = a * 72057594037927936 := by
  rw [nat_shiftLeft_eq_mul_pow]

private theorem siPackQR56_pos0 (n : Nat) :
    siPackQR56 ⟨Int.ofNat (Nat.succ n), 0⟩ = .pos ((n + 1) * 72057594037927936) ((n + 1) * 72057594037927936) := by
  unfold siPackQR56; simp only [nat_shl56]

private theorem siPackQR56_posS (n d : Nat) :
    siPackQR56 ⟨Int.ofNat (Nat.succ n), Nat.succ d⟩ =
      let num := (n + 1) * 72057594037927936
      let den := d + 2
      let q0 := num / den
      .pos q0 (if num % den == 0 then q0 else q0 + 1) := by
  unfold siPackQR56; simp only [nat_shl56]

private theorem siPackQR56_neg0 (n : Nat) :
    siPackQR56 ⟨Int.negSucc n, 0⟩ = .neg ((n + 1) * 72057594037927936) ((n + 1) * 72057594037927936) := by
  unfold siPackQR56; simp only [nat_shl56]

private theorem siPackQR56_negS (n d : Nat) :
    siPackQR56 ⟨Int.negSucc n, Nat.succ d⟩ =
      let num := (n + 1) * 72057594037927936
      let den := d + 2
      let q0 := num / den
      .neg (if num % den == 0 then q0 else q0 + 1) q0 := by
  unfold siPackQR56; simp only [nat_shl56]

private theorem nat_ceil_div_eq_ite (num den : Nat) (hden : 0 < den) :
    (num + den - 1) / den = if num % den == 0 then num / den else num / den + 1 := by
  have hdm := Nat.div_add_mod num den
  have hml := Nat.mod_lt num hden
  by_cases hm : num % den = 0
  · simp only [hm, beq_self_eq_true, ↓reduceIte]
    have hnum : num = den * (num / den) := by omega
    have h1 : num + den - 1 = (den - 1) + den * (num / den) := by omega
    rw [h1, Nat.add_mul_div_left _ _ hden, Nat.div_eq_of_lt (by omega : den - 1 < den), Nat.zero_add]
  · have hb : (num % den == 0) = false := by
      cases h : (num % den == 0)
      · rfl
      · exact absurd (eq_of_beq h) hm
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have h1 : num + den - 1 = (num % den - 1) + den * (num / den + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h1, Nat.add_mul_div_left _ _ hden, Nat.div_eq_of_lt (by omega : num % den - 1 < den), Nat.zero_add]

private theorem neg_ediv_pos_nat (num den : Nat) (hden : 0 < den) :
    -Int.ediv (-(num : Int)) (den : Int) =
      Int.ofNat (if num % den == 0 then num / den else num / den + 1) := by
  rw [int_neg_ediv_neg_nat num den hden, nat_ceil_div_eq_ite num den hden]; rfl

private theorem fqiToSI_pos_pair (lo hi : Nat) (hhi : 0 < hi) :
    fqiToSI ⟨Int.ofNat lo, Int.ofNat hi⟩ = .pos lo hi := by
  cases hi with
  | zero => omega
  | succ m => rfl

private theorem fqiToSI_neg_pair (lo hi : Nat) (hlo : 0 < lo) :
    fqiToSI ⟨-Int.ofNat lo, -Int.ofNat hi⟩ = .neg lo hi := by
  cases lo with
  | zero => omega
  | succ lm =>
    cases hi with
    | zero => rfl
    | succ hm => rfl

private theorem div_ceil_pos (num den : Nat) (hnum : 0 < num) (_hden : 0 < den) :
    0 < (if num % den == 0 then num / den else num / den + 1) := by
  have hdm := Nat.div_add_mod num den
  by_cases hm : num % den = 0
  · simp only [hm, beq_self_eq_true, ↓reduceIte]
    cases hq : num / den with
    | zero => rw [hq, hm] at hdm; omega
    | succ _ => exact Nat.succ_pos _
  · have hb : (num % den == 0) = false := by
      cases h : (num % den == 0)
      · rfl
      · exact absurd (eq_of_beq h) hm
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact Nat.succ_pos _

private theorem fqiToSI_fPackQR56 (q : OxI.QR) : fqiToSI (fPackQR56 q) = siPackQR56 q := by
  rcases q with ⟨qn, qd⟩
  cases qn with
  | ofNat n =>
    cases n with
    | zero =>
      unfold fPackQR56 fqiToSI siPackQR56 pS56; dsimp only
      have h0 : Int.ediv (0 : Int) ((qd : Int) + 1) = 0 := Int.zero_ediv _
      rw [show (Int.ofNat 0 : Int) * 72057594037927936 = 0 from rfl, Int.neg_zero, h0]; rfl
    | succ n' =>
      have hnum : 0 < (n' + 1) * 72057594037927936 := Nat.mul_pos (Nat.succ_pos n') (by decide)
      have hden : 0 < qd + 1 := Nat.succ_pos qd
      have hcast : (Int.ofNat (n' + 1) : Int) * (72057594037927936 : Int) =
          (((n' + 1) * 72057594037927936 : Nat) : Int) :=
        (Int.natCast_mul (n' + 1) 72057594037927936).symm
      have hdcast : (qd : Int) + 1 = ((qd + 1 : Nat) : Int) := by omega
      have hlo : Int.ediv ((((n' + 1) * 72057594037927936 : Nat) : Int)) ((qd + 1 : Nat) : Int) =
          Int.ofNat (((n' + 1) * 72057594037927936) / (qd + 1)) :=
        (Int.natCast_ediv _ _).symm
      have hhi := neg_ediv_pos_nat ((n' + 1) * 72057594037927936) (qd + 1) hden
      have hhi_pos := div_ceil_pos ((n' + 1) * 72057594037927936) (qd + 1) hnum hden
      cases qd with
      | zero =>
        rw [siPackQR56_pos0]; unfold fPackQR56 pS56; dsimp only
        rw [hcast, hdcast, hlo, hhi]
        simp only [Nat.zero_add, Nat.mod_one, beq_self_eq_true, ↓reduceIte, Nat.div_one]
        exact fqiToSI_pos_pair _ _ hnum
      | succ d' =>
        rw [siPackQR56_posS]; unfold fPackQR56 pS56; dsimp only
        rw [hcast, hdcast, hlo, hhi]
        exact fqiToSI_pos_pair _ _ hhi_pos
  | negSucc n' =>
    have hnum : 0 < (n' + 1) * 72057594037927936 := Nat.mul_pos (Nat.succ_pos n') (by decide)
    have hden : 0 < qd + 1 := Nat.succ_pos qd
    have hcast : (Int.negSucc n' : Int) * (72057594037927936 : Int) =
        -(((n' + 1) * 72057594037927936 : Nat) : Int) := by
      rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_mul]; simp [Int.natCast_add]
    have hdcast : (qd : Int) + 1 = ((qd + 1 : Nat) : Int) := by omega
    have hlo_neg := neg_ediv_pos_nat ((n' + 1) * 72057594037927936) (qd + 1) hden
    have hlo : Int.ediv (-(((n' + 1) * 72057594037927936 : Nat) : Int)) ((qd + 1 : Nat) : Int) =
        -Int.ofNat (if ((n' + 1) * 72057594037927936) % (qd + 1) == 0
          then ((n' + 1) * 72057594037927936) / (qd + 1)
          else ((n' + 1) * 72057594037927936) / (qd + 1) + 1) := by omega
    have hhi : -Int.ediv (-(-(((n' + 1) * 72057594037927936 : Nat) : Int))) ((qd + 1 : Nat) : Int) =
        -Int.ofNat (((n' + 1) * 72057594037927936) / (qd + 1)) := by
      rw [Int.neg_neg]; exact congrArg Neg.neg (Int.natCast_ediv _ _).symm
    have hlo_pos := div_ceil_pos ((n' + 1) * 72057594037927936) (qd + 1) hnum hden
    cases qd with
    | zero =>
      rw [siPackQR56_neg0]; unfold fPackQR56 pS56; dsimp only
      rw [hcast, hdcast, hlo, hhi]
      simp only [Nat.zero_add, Nat.mod_one, beq_self_eq_true, ↓reduceIte, Nat.div_one]
      exact fqiToSI_neg_pair _ _ hnum
    | succ d' =>
      rw [siPackQR56_negS]; unfold fPackQR56 pS56; dsimp only
      rw [hcast, hdcast, hlo, hhi]
      exact fqiToSI_neg_pair _ _ hlo_pos

theorem flatBox56ToSBox_mkFlatBox56 {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    flatBox56ToSBox (mkFlatBox56 b) = mkSBox56 b := by
  have hm := mkSBox56_matches_mkFlatBox56 hv
  rw [mkSBox56_eq]
  unfold flatBox56ToSBox mkFlatBox56 mkSBox56Spec; dsimp only
  have hc0 := fqiToSI_fPackQR56 (Kepler.Nli.Engines.OxCompact.qrMid (b.lo 0) (b.hi 0))
  have hc1 := fqiToSI_fPackQR56 (Kepler.Nli.Engines.OxCompact.qrMid (b.lo 1) (b.hi 1))
  have hc2 := fqiToSI_fPackQR56 (Kepler.Nli.Engines.OxCompact.qrMid (b.lo 2) (b.hi 2))
  have hc3 := fqiToSI_fPackQR56 (Kepler.Nli.Engines.OxCompact.qrMid (b.lo 3) (b.hi 3))
  have hc4 := fqiToSI_fPackQR56 (Kepler.Nli.Engines.OxCompact.qrMid (b.lo 4) (b.hi 4))
  have hc5 := fqiToSI_fPackQR56 (Kepler.Nli.Engines.OxCompact.qrMid (b.lo 5) (b.hi 5))
  have hall : ∀ i : Fin 6, 0 ≤ (qrRad (b.lo i) (b.hi i)).n := fun i =>
    qrRad_n_nonneg (List.all_eq_true.mp hv i (List.mem_finRange i))
  have hw : ∀ q : OxI.QR, 0 ≤ q.n → (fPackQRUp56 q).toNat = packQRUpNat56 q := fun q hq => by
    rw [← packQRUpNat56_int_eq q hq]; rfl
  have ha : ∀ q : OxI.QR, 0 ≤ q.n → decide (0 < fPackQRUp56 q) = decide (0 < packQRUpNat56 q) := fun q hq => by
    rw [← packQRUpNat56_int_eq q hq]; by_cases h : 0 < packQRUpNat56 q <;> simp [h]
  rw [hc0, hc1, hc2, hc3, hc4, hc5,
      hw _ (hall 0), hw _ (hall 1), hw _ (hall 2), hw _ (hall 3), hw _ (hall 4), hw _ (hall 5),
      ha _ (hall 0), ha _ (hall 1), ha _ (hall 2), ha _ (hall 3), ha _ (hall 4), ha _ (hall 5)]

/-! ## 3. `sCheckQuadCert56_imp` -/

private theorem bool_ite_false (c : Bool) (x y : Int) (hc : c = false) : (if c then x else y) = y := by
  rw [hc]; rfl

private theorem bool_ite_true (c : Bool) (x y : Int) (hc : c = true) : (if c then x else y) = x := by
  rw [hc]; rfl

private theorem sQuadCostOne_pos_unfold (wi : Nat) (gi eii : SI) (off d : Nat)
    (h : snSub (siLoSN eii) (.pos off) = .pos d) :
    sQuadCostOne true wi gi eii off =
      Bool.casesOn (Nat.beq d Nat.zero)
        (Bool.casesOn (Nat.ble (Nat.mul (siAbsK gi) 72057594037927936) (Nat.mul d wi))
          (snSub (.pos (snNatCeilShift56 (Nat.mul (siAbsK gi) wi)))
                 (.pos (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113)))
          (.pos (snNatCeilDiv (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d))))
        (.pos (snNatCeilShift56 (Nat.mul (siAbsK gi) wi))) := by
  unfold sQuadCostOne; rw [h]

private theorem sQuadCostOne_neg_unfold (wi : Nat) (gi eii : SI) (off d : Nat)
    (h : snSub (siLoSN eii) (.pos off) = .neg d) :
    sQuadCostOne true wi gi eii off =
      .pos (Nat.add (snNatCeilShift56 (Nat.mul (siAbsK gi) wi))
                    (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi))) := by
  unfold sQuadCostOne; rw [h]

private theorem sQuadCostOne_pos0 (wi : Nat) (gi : SI) :
    snToInt (.pos (snNatCeilShift56 (Nat.mul (siAbsK gi) wi))) =
      fCeilDiv ((siAbsK gi : Int) * (wi : Int)) pS56 - pFloorDiv ((0 : Int) * (wi : Int) * (wi : Int)) cholTwoPS2At56 := by
  dsimp only [snToInt, pFloorDiv]
  rw [snNatCeilShift56_eq (Nat.mul (siAbsK gi) wi)]
  have hmul0 : ((Nat.mul (siAbsK gi) wi : Nat) : Int) = (siAbsK gi : Int) * (wi : Int) := Int.natCast_mul _ _
  have hze : Int.ediv 0 cholTwoPS2At56 = 0 := Int.zero_ediv _
  rw [hmul0, Int.zero_mul, Int.zero_mul, hze, Int.sub_zero]

private theorem sQuadCostOne_pos_le (gi : SI) (d : Nat) (hd : 0 < d) :
    snToInt (.pos (snNatCeilDiv (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d))) =
      fCeilDiv ((siAbsK gi : Int) * (siAbsK gi : Int)) (2 * (d : Int)) := by
  dsimp only [snToInt]
  rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d; omega)]
  simp only [show Nat.mul (siAbsK gi) (siAbsK gi) = siAbsK gi * siAbsK gi from rfl,
    show Nat.mul 2 d = 2 * d from rfl, Int.natCast_mul]
  rfl

private theorem sQuadCostOne_pos_gt (wi : Nat) (gi : SI) (d : Nat) :
    snToInt (snSub (.pos (snNatCeilShift56 (Nat.mul (siAbsK gi) wi)))
                   (.pos (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113))) =
      fCeilDiv ((siAbsK gi : Int) * (wi : Int)) pS56 - pFloorDiv ((d : Int) * (wi : Int) * (wi : Int)) cholTwoPS2At56 := by
  rw [snToInt_sub]; dsimp only [snToInt]
  rw [snNatCeilShift56_eq (Nat.mul (siAbsK gi) wi), nat_shr113]
  rw [show ((Nat.mul (siAbsK gi) wi : Nat) : Int) = (siAbsK gi : Int) * (wi : Int) from Int.natCast_mul _ _]
  congr 1

private theorem sQuadCostOne_neg_body (wi : Nat) (gi : SI) (d : Nat) :
    snToInt (.pos (Nat.add (snNatCeilShift56 (Nat.mul (siAbsK gi) wi))
                          (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi)))) =
      fCeilDiv ((siAbsK gi : Int) * (wi : Int)) pS56 - pFloorDiv (-(d : Int) * (wi : Int) * (wi : Int)) cholTwoPS2At56 := by
  dsimp only [snToInt]
  have haddN : ∀ x y : Nat, Nat.add x y = x + y := fun _ _ => rfl
  have hmulN : ∀ x y : Nat, Nat.mul x y = x * y := fun _ _ => rfl
  rw [haddN, Int.natCast_add, snNatCeilShift56_eq, snNatCeilShift113_neg_eq]
  simp only [hmulN, Int.natCast_mul]
  have hmul : -((d : Int)) * (wi : Int) * (wi : Int) = -((d : Int) * (wi : Int) * (wi : Int)) := by simp only [Int.neg_mul]
  rw [hmul, Int.sub_eq_add_neg]

private theorem sQuadCostOne_pos_eq (wi : Nat) (gi : SI) (d : Nat) :
    snToInt (Bool.casesOn (Nat.beq d Nat.zero)
      (Bool.casesOn (Nat.ble (Nat.mul (siAbsK gi) 72057594037927936) (Nat.mul d wi))
        (snSub (.pos (snNatCeilShift56 (Nat.mul (siAbsK gi) wi)))
               (.pos (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113)))
        (.pos (snNatCeilDiv (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d))))
      (.pos (snNatCeilShift56 (Nat.mul (siAbsK gi) wi)))) =
    if (decide (0 < (d : Int)) && decide ((siAbsK gi : Int) * pS56 ≤ (d : Int) * (wi : Int))) then
      fCeilDiv ((siAbsK gi : Int) * (siAbsK gi : Int)) (2 * (d : Int))
    else
      fCeilDiv ((siAbsK gi : Int) * (wi : Int)) pS56 - pFloorDiv ((d : Int) * (wi : Int) * (wi : Int)) cholTwoPS2At56 := by
  by_cases hd0 : d = Nat.zero
  · subst hd0
    have hl : Nat.beq Nat.zero Nat.zero = true := rfl
    have hc : (decide ((0 : Int) < (Nat.zero : Int)) && decide ((siAbsK gi : Int) * pS56 ≤ (Nat.zero : Int) * (wi : Int))) = false := by
      have : ¬((0 : Int) < 0) := by omega
      rw [show (Nat.zero : Int) = 0 from rfl, decide_eq_false this, Bool.false_and]
    rw [hl]
    exact Eq.trans (sQuadCostOne_pos0 wi gi) (bool_ite_false _ _ _ hc).symm
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hpos : (0 : Int) < (d : Int) := by omega
    have hl : Nat.beq d Nat.zero = false := by
      cases h : Nat.beq d Nat.zero
      · rfl
      · exact absurd (nat_beq_true h) hd0
    rw [hl]
    by_cases hle : Nat.mul (siAbsK gi) 72057594037927936 ≤ Nat.mul d wi
    · have hb : Nat.ble (Nat.mul (siAbsK gi) 72057594037927936) (Nat.mul d wi) = true := Nat.ble_eq.mpr hle
      have hleI : (siAbsK gi : Int) * pS56 ≤ (d : Int) * (wi : Int) := by
        unfold pS56; simpa [Int.natCast_mul] using Int.ofNat_le.mpr hle
      have hc : (decide ((0 : Int) < (d : Int)) && decide ((siAbsK gi : Int) * pS56 ≤ (d : Int) * (wi : Int))) = true := by
        rw [decide_eq_true hpos, decide_eq_true hleI, Bool.and_self]
      rw [hb]
      exact Eq.trans (sQuadCostOne_pos_le gi d hd) (bool_ite_true _ _ _ hc).symm
    · have hb : Nat.ble (Nat.mul (siAbsK gi) 72057594037927936) (Nat.mul d wi) = false := by
        cases h : Nat.ble (Nat.mul (siAbsK gi) 72057594037927936) (Nat.mul d wi)
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hle
      have hnot : ¬((siAbsK gi : Int) * pS56 ≤ (d : Int) * (wi : Int)) := by
        unfold pS56; intro h; exact hle (Int.ofNat_le.mp (by simpa [Int.natCast_mul] using h))
      have hc : (decide ((0 : Int) < (d : Int)) && decide ((siAbsK gi : Int) * pS56 ≤ (d : Int) * (wi : Int))) = false := by
        rw [decide_eq_false hnot, Bool.and_false]
      rw [hb]
      exact Eq.trans (sQuadCostOne_pos_gt wi gi d) (bool_ite_false _ _ _ hc).symm

private theorem sQuadCostOne_neg_eq (wi : Nat) (gi : SI) (d : Nat) :
    snToInt (.pos (Nat.add (snNatCeilShift56 (Nat.mul (siAbsK gi) wi))
                          (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi)))) =
    if (decide (0 < -(d : Int)) && decide ((siAbsK gi : Int) * pS56 ≤ -(d : Int) * (wi : Int))) then
      fCeilDiv ((siAbsK gi : Int) * (siAbsK gi : Int)) (2 * -(d : Int))
    else
      fCeilDiv ((siAbsK gi : Int) * (wi : Int)) pS56 - pFloorDiv (-(d : Int) * (wi : Int) * (wi : Int)) cholTwoPS2At56 :=
  have hc : (decide ((0 : Int) < -(d : Int)) && decide ((siAbsK gi : Int) * pS56 ≤ -(d : Int) * (wi : Int))) = false := by
    have : ¬((0 : Int) < -(d : Int)) := by omega
    rw [decide_eq_false this, Bool.false_and]
  Eq.trans (sQuadCostOne_neg_body wi gi d) (bool_ite_false _ _ _ hc).symm

private theorem sQuadCostOne_true_aux (wi : Nat) (gi eii : SI) (off : Nat) (s : SN)
    (hs : snSub (siLoSN eii) (.pos off) = s) :
    snToInt (sQuadCostOne true wi gi eii off) =
      if (decide (0 < snToInt s) && decide ((siAbsK gi : Int) * pS56 ≤ snToInt s * (wi : Int))) then
        fCeilDiv ((siAbsK gi : Int) * (siAbsK gi : Int)) (2 * snToInt s)
      else
        fCeilDiv ((siAbsK gi : Int) * (wi : Int)) pS56 -
          pFloorDiv (snToInt s * (wi : Int) * (wi : Int)) cholTwoPS2At56 :=
  match s, hs with
  | .pos d, h => Eq.trans (congrArg snToInt (sQuadCostOne_pos_unfold wi gi eii off d h)) (sQuadCostOne_pos_eq wi gi d)
  | .neg d, h => Eq.trans (congrArg snToInt (sQuadCostOne_neg_unfold wi gi eii off d h)) (sQuadCostOne_neg_eq wi gi d)

private theorem sQuadCostOne_eq (act : Bool) (wi : Nat) (gi eii : SI) (off : Nat) :
    snToInt (sQuadCostOne act wi gi eii off) =
      if !act then 0
      else
        let Gi := fIabs (siToFQI gi)
        let di := (siToFQI eii).lo - (off : Int)
        if 0 < di && Gi * pS56 ≤ di * (wi : Int) then
          fCeilDiv (Gi * Gi) (2 * di)
        else
          fCeilDiv (Gi * (wi : Int)) pS56 - pFloorDiv (di * (wi : Int) * (wi : Int)) cholTwoPS2At56 := by
  cases act with
  | false => rfl
  | true =>
    have hG : (siAbsK gi : Int) = fIabs (siToFQI gi) := siAbsK_int_eq gi
    have hdi : snToInt (snSub (siLoSN eii) (.pos off)) = (siToFQI eii).lo - (off : Int) := by
      rw [snToInt_sub, siLoSN_eq]; rfl
    have h := sQuadCostOne_true_aux wi gi eii off (snSub (siLoSN eii) (.pos off)) rfl
    rw [hG, hdi] at h
    exact h

private theorem off_term_nat_eq (actj : Bool) (hij wj wi : Nat) (hwi : 0 < wi) :
    (snNatCeilDiv (Nat.mul (Bool.casesOn actj Nat.zero hij) wj) wi : Int) =
      if !actj then 0 else fCeilDiv ((hij : Int) * (wj : Int)) (wi : Int) := by
  cases actj with
  | false => simp [snNatCeilDiv]
  | true =>
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [snNatCeilDiv_eq _ _ hwi]; rfl

theorem foldl_fin6_off0 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc j => if j == (0 : Fin 6) || !act j then acc else acc + f j) 0 =
      ((((if !act 1 then 0 else f 1) + (if !act 2 then 0 else f 2)) +
        (if !act 3 then 0 else f 3)) + (if !act 4 then 0 else f 4)) + (if !act 5 then 0 else f 5) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show ((0 : Fin 6) == 0) = true from rfl,
    show ((1 : Fin 6) == 0) = false from rfl, show ((2 : Fin 6) == 0) = false from rfl,
    show ((3 : Fin 6) == 0) = false from rfl, show ((4 : Fin 6) == 0) = false from rfl,
    show ((5 : Fin 6) == 0) = false from rfl,
    Bool.true_or, Bool.false_or, ↓reduceIte, Int.zero_add]
  cases act 1 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add] <;>
  cases act 2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 3 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 4 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 5 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem foldl_fin6_off1 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc j => if j == (1 : Fin 6) || !act j then acc else acc + f j) 0 =
      ((((if !act 0 then 0 else f 0) + (if !act 2 then 0 else f 2)) +
        (if !act 3 then 0 else f 3)) + (if !act 4 then 0 else f 4)) + (if !act 5 then 0 else f 5) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show ((0 : Fin 6) == 1) = false from rfl,
    show ((1 : Fin 6) == 1) = true from rfl, show ((2 : Fin 6) == 1) = false from rfl,
    show ((3 : Fin 6) == 1) = false from rfl, show ((4 : Fin 6) == 1) = false from rfl,
    show ((5 : Fin 6) == 1) = false from rfl,
    Bool.true_or, Bool.false_or, ↓reduceIte, Int.zero_add]
  cases act 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add] <;>
  cases act 2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 3 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 4 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 5 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem foldl_fin6_off2 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc j => if j == (2 : Fin 6) || !act j then acc else acc + f j) 0 =
      ((((if !act 0 then 0 else f 0) + (if !act 1 then 0 else f 1)) +
        (if !act 3 then 0 else f 3)) + (if !act 4 then 0 else f 4)) + (if !act 5 then 0 else f 5) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show ((0 : Fin 6) == 2) = false from rfl,
    show ((1 : Fin 6) == 2) = false from rfl, show ((2 : Fin 6) == 2) = true from rfl,
    show ((3 : Fin 6) == 2) = false from rfl, show ((4 : Fin 6) == 2) = false from rfl,
    show ((5 : Fin 6) == 2) = false from rfl,
    Bool.true_or, Bool.false_or, ↓reduceIte, Int.zero_add]
  cases act 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add] <;>
  cases act 1 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 3 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 4 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 5 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem foldl_fin6_off3 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc j => if j == (3 : Fin 6) || !act j then acc else acc + f j) 0 =
      ((((if !act 0 then 0 else f 0) + (if !act 1 then 0 else f 1)) +
        (if !act 2 then 0 else f 2)) + (if !act 4 then 0 else f 4)) + (if !act 5 then 0 else f 5) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show ((0 : Fin 6) == 3) = false from rfl,
    show ((1 : Fin 6) == 3) = false from rfl, show ((2 : Fin 6) == 3) = false from rfl,
    show ((3 : Fin 6) == 3) = true from rfl, show ((4 : Fin 6) == 3) = false from rfl,
    show ((5 : Fin 6) == 3) = false from rfl,
    Bool.true_or, Bool.false_or, ↓reduceIte, Int.zero_add]
  cases act 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add] <;>
  cases act 1 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 4 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 5 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem foldl_fin6_off4 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc j => if j == (4 : Fin 6) || !act j then acc else acc + f j) 0 =
      ((((if !act 0 then 0 else f 0) + (if !act 1 then 0 else f 1)) +
        (if !act 2 then 0 else f 2)) + (if !act 3 then 0 else f 3)) + (if !act 5 then 0 else f 5) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show ((0 : Fin 6) == 4) = false from rfl,
    show ((1 : Fin 6) == 4) = false from rfl, show ((2 : Fin 6) == 4) = false from rfl,
    show ((3 : Fin 6) == 4) = false from rfl, show ((4 : Fin 6) == 4) = true from rfl,
    show ((5 : Fin 6) == 4) = false from rfl,
    Bool.true_or, Bool.false_or, ↓reduceIte, Int.zero_add]
  cases act 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add] <;>
  cases act 1 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 3 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 5 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem foldl_fin6_off5 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc j => if j == (5 : Fin 6) || !act j then acc else acc + f j) 0 =
      ((((if !act 0 then 0 else f 0) + (if !act 1 then 0 else f 1)) +
        (if !act 2 then 0 else f 2)) + (if !act 3 then 0 else f 3)) + (if !act 4 then 0 else f 4) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show ((0 : Fin 6) == 5) = false from rfl,
    show ((1 : Fin 6) == 5) = false from rfl, show ((2 : Fin 6) == 5) = false from rfl,
    show ((3 : Fin 6) == 5) = false from rfl, show ((4 : Fin 6) == 5) = false from rfl,
    show ((5 : Fin 6) == 5) = true from rfl,
    Bool.true_or, Bool.false_or, ↓reduceIte, Int.zero_add]
  cases act 0 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.zero_add] <;>
  cases act 1 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 2 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 3 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
  cases act 4 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.add_zero]

theorem sJetE_00 (r : SJet56) : (sJetToFlatJet6 r).getE 0 0 = siToFQI (sJetE r).r012.e00 := by cases r <;> rfl
theorem sJetE_10 (r : SJet56) : (sJetToFlatJet6 r).getE 1 0 = siToFQI (sJetE r).r012.e10 := by cases r <;> rfl
private theorem sJetE_01 (r : SJet56) : (sJetToFlatJet6 r).getE 0 1 = siToFQI (sJetE r).r012.e10 := by cases r <;> rfl
theorem sJetE_11 (r : SJet56) : (sJetToFlatJet6 r).getE 1 1 = siToFQI (sJetE r).r012.e11 := by cases r <;> rfl
theorem sJetE_20 (r : SJet56) : (sJetToFlatJet6 r).getE 2 0 = siToFQI (sJetE r).r012.e20 := by cases r <;> rfl
private theorem sJetE_02 (r : SJet56) : (sJetToFlatJet6 r).getE 0 2 = siToFQI (sJetE r).r012.e20 := by cases r <;> rfl
theorem sJetE_21 (r : SJet56) : (sJetToFlatJet6 r).getE 2 1 = siToFQI (sJetE r).r012.e21 := by cases r <;> rfl
private theorem sJetE_12 (r : SJet56) : (sJetToFlatJet6 r).getE 1 2 = siToFQI (sJetE r).r012.e21 := by cases r <;> rfl
theorem sJetE_22 (r : SJet56) : (sJetToFlatJet6 r).getE 2 2 = siToFQI (sJetE r).r012.e22 := by cases r <;> rfl
theorem sJetE_30 (r : SJet56) : (sJetToFlatJet6 r).getE 3 0 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e30 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
private theorem sJetE_03 (r : SJet56) : (sJetToFlatJet6 r).getE 0 3 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e30 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
theorem sJetE_31 (r : SJet56) : (sJetToFlatJet6 r).getE 3 1 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e31 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
private theorem sJetE_13 (r : SJet56) : (sJetToFlatJet6 r).getE 1 3 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e31 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
theorem sJetE_32 (r : SJet56) : (sJetToFlatJet6 r).getE 3 2 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e32 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
private theorem sJetE_23 (r : SJet56) : (sJetToFlatJet6 r).getE 2 3 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e32 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
theorem sJetE_33 (r : SJet56) : (sJetToFlatJet6 r).getE 3 3 = siToFQI (Option.casesOn (sJetE r).r3 sRow3Zero (fun x => x) : SRow3).e33 := by cases r with | full _ _ e => rcases e with ⟨_, r3, _, _⟩; cases r3 <;> rfl | _ => rfl
theorem sJetE_40 (r : SJet56) : (sJetToFlatJet6 r).getE 4 0 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e40 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
private theorem sJetE_04 (r : SJet56) : (sJetToFlatJet6 r).getE 0 4 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e40 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
theorem sJetE_41 (r : SJet56) : (sJetToFlatJet6 r).getE 4 1 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e41 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
private theorem sJetE_14 (r : SJet56) : (sJetToFlatJet6 r).getE 1 4 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e41 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
theorem sJetE_42 (r : SJet56) : (sJetToFlatJet6 r).getE 4 2 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e42 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
private theorem sJetE_24 (r : SJet56) : (sJetToFlatJet6 r).getE 2 4 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e42 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
theorem sJetE_43 (r : SJet56) : (sJetToFlatJet6 r).getE 4 3 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e43 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
private theorem sJetE_34 (r : SJet56) : (sJetToFlatJet6 r).getE 3 4 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e43 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
theorem sJetE_44 (r : SJet56) : (sJetToFlatJet6 r).getE 4 4 = siToFQI (Option.casesOn (sJetE r).r4 sRow4Zero (fun x => x) : SRow4).e44 := by cases r with | full _ _ e => rcases e with ⟨_, _, r4, _⟩; cases r4 <;> rfl | _ => rfl
theorem sJetE_50 (r : SJet56) : (sJetToFlatJet6 r).getE 5 0 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e50 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
private theorem sJetE_05 (r : SJet56) : (sJetToFlatJet6 r).getE 0 5 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e50 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
theorem sJetE_51 (r : SJet56) : (sJetToFlatJet6 r).getE 5 1 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e51 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
private theorem sJetE_15 (r : SJet56) : (sJetToFlatJet6 r).getE 1 5 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e51 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
theorem sJetE_52 (r : SJet56) : (sJetToFlatJet6 r).getE 5 2 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e52 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
private theorem sJetE_25 (r : SJet56) : (sJetToFlatJet6 r).getE 2 5 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e52 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
theorem sJetE_53 (r : SJet56) : (sJetToFlatJet6 r).getE 5 3 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e53 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
private theorem sJetE_35 (r : SJet56) : (sJetToFlatJet6 r).getE 3 5 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e53 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
theorem sJetE_54 (r : SJet56) : (sJetToFlatJet6 r).getE 5 4 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e54 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
private theorem sJetE_45 (r : SJet56) : (sJetToFlatJet6 r).getE 4 5 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e54 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl
theorem sJetE_55 (r : SJet56) : (sJetToFlatJet6 r).getE 5 5 = siToFQI (Option.casesOn (sJetE r).r5 sRow5Zero (fun x => x) : SRow5).e55 := by cases r with | full _ _ e => rcases e with ⟨_, _, _, r5⟩; cases r5 <;> rfl | _ => rfl

private theorem signedQuadCost_lt (c0 c1 c2 c3 c4 c5 : SN) (upper : Nat)
    (hok : SN.casesOn (snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5))
      (fun total => Nat.ble (total + 1) upper)
      (fun total => Bool.casesOn (Nat.beq total 0) true (Nat.ble 1 upper)) = true) :
    snToInt c0 + snToInt c1 + snToInt c2 + snToInt c3 + snToInt c4 + snToInt c5 <
      (upper : Int) := by
  have hsum : snToInt (snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5)) =
      snToInt c0 + snToInt c1 + snToInt c2 + snToInt c3 + snToInt c4 + snToInt c5 := by
    simp only [snToInt_add]; omega
  rw [← hsum]
  have hsn_lt : ∀ s : SN,
      SN.casesOn s (fun tot => Nat.ble (Nat.add tot (Nat.succ Nat.zero)) upper)
        (fun tot => Bool.casesOn (Nat.beq tot Nat.zero) true (Nat.ble (Nat.succ Nat.zero) upper)) = true →
      snToInt s < (upper : Int) := by
    intro s hs
    cases s with
    | pos tot =>
      have hle := nat_ble_true hs
      change tot + 1 ≤ upper at hle
      dsimp only [snToInt]; omega
    | neg tot =>
      cases ht0 : Nat.beq tot Nat.zero with
      | true =>
        have hs' : Nat.ble (Nat.succ Nat.zero) upper = true := by rw [Nat.beq_eq.mp ht0] at hs; exact hs
        have hv1 := nat_ble_true hs'
        dsimp only [snToInt]; omega
      | false =>
        have ht : tot ≠ 0 := by intro h; rw [Nat.beq_eq.mpr h] at ht0; cases ht0
        dsimp only [snToInt]; omega
  exact hsn_lt _ hok

private theorem flatBox_active {sb : SBox56} {fb : FlatBox56} (hm : SBoxMatchesFlat sb fb)
    (i : Fin 6) : fb.getA i = match i.val with
      | 0 => sb.a.a0
      | 1 => sb.a.a1
      | 2 => sb.a.a2
      | 3 => sb.a.a3
      | 4 => sb.a.a4
      | _ => sb.a.a5 := by
  obtain ⟨i, hi⟩ := i
  have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm.a0.symm
  · exact hm.a1.symm
  · exact hm.a2.symm
  · exact hm.a3.symm
  · exact hm.a4.symm
  · exact hm.a5.symm

private theorem flatBox_width {sb : SBox56} {fb : FlatBox56} (hm : SBoxMatchesFlat sb fb)
    (i : Fin 6) : fb.getW i = match i.val with
      | 0 => (sb.w.w0 : Int)
      | 1 => (sb.w.w1 : Int)
      | 2 => (sb.w.w2 : Int)
      | 3 => (sb.w.w3 : Int)
      | 4 => (sb.w.w4 : Int)
      | _ => (sb.w.w5 : Int) := by
  obtain ⟨i, hi⟩ := i
  have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm.w0.symm
  · exact hm.w1.symm
  · exact hm.w2.symm
  · exact hm.w3.symm
  · exact hm.w4.symm
  · exact hm.w5.symm

private theorem sCheckQuadCert56_imp_aux (sb : SBox56) (fb : FlatBox56)
    (hm : SBoxMatchesFlat sb fb) (root : SJet56)
    (hok : sCheckQuadCert56 sb root = true) :
    pCheckQuadCert56 fb (sJetToFlatJet6 root) = true := by
  unfold sCheckQuadCert56 at hok
  cases hval : root.val with
  | zero | neg _ _ | mix _ _ => rw [hval] at hok; cases hok
  | pos vLo vHi =>
    rw [hval] at hok
    dsimp only at hok
    have hvlo : (sJetToFlatJet6 root).v.lo = (vLo : Int) := by
      cases root <;> simp only [SJet56.val] at hval <;> subst hval <;> rfl
    have hg0 : siToFQI (sJetG root).p0 = (sJetToFlatJet6 root).g0 := by cases root <;> rfl
    have hg1 : siToFQI (sJetG root).p1 = (sJetToFlatJet6 root).g1 := by cases root <;> rfl
    have hg2 : siToFQI (sJetG root).p2 = (sJetToFlatJet6 root).g2 := by cases root <;> rfl
    have hg3 : siToFQI (sJetG root).p3 = (sJetToFlatJet6 root).g3 := by cases root <;> rfl
    have hg4 : siToFQI (sJetG root).p4 = (sJetToFlatJet6 root).g4 := by cases root <;> rfl
    have hg5 : siToFQI (sJetG root).p5 = (sJetToFlatJet6 root).g5 := by cases root <;> rfl
    let g : SVec6 := SJet56.casesOn root (fun _ => sVecZeroN) (fun _ g => g) (fun _ g _ => g)
    let e : SHess6 := SJet56.casesOn root (fun _ => sHessZero) (fun _ _ => sHessZero) (fun _ _ e => e)
    let r012 := e.r012
    let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero (fun r => r)
    let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero (fun r => r)
    let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero (fun r => r)
    have hr3 : r3 = e.r3.getD sRow3Zero := by dsimp only [r3]; cases e.r3 <;> rfl
    have hr4 : r4 = e.r4.getD sRow4Zero := by dsimp only [r4]; cases e.r4 <;> rfl
    have hr5 : r5 = e.r5.getD sRow5Zero := by dsimp only [r5]; cases e.r5 <;> rfl
    let h10 : Nat := Bool.casesOn sb.a.a1 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (siAbsK r012.e10))
    let h20 : Nat := Bool.casesOn sb.a.a2 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (siAbsK r012.e20))
    let h21 : Nat := Bool.casesOn sb.a.a2 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (siAbsK r012.e21))
    let h30 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (siAbsK r3.e30))
    let h31 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (siAbsK r3.e31))
    let h32 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Bool.casesOn sb.a.a2 Nat.zero (siAbsK r3.e32))
    let h40 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (siAbsK r4.e40))
    let h41 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (siAbsK r4.e41))
    let h42 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a2 Nat.zero (siAbsK r4.e42))
    let h43 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a3 Nat.zero (siAbsK r4.e43))
    let h50 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (siAbsK r5.e50))
    let h51 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (siAbsK r5.e51))
    let h52 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a2 Nat.zero (siAbsK r5.e52))
    let h53 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a3 Nat.zero (siAbsK r5.e53))
    let h54 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a4 Nat.zero (siAbsK r5.e54))
    let off0 : Nat := Bool.casesOn sb.a.a0 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 sb.w.w1) sb.w.w0) (snNatCeilDiv (Nat.mul h20 sb.w.w2) sb.w.w0)) (snNatCeilDiv (Nat.mul h30 sb.w.w3) sb.w.w0)) (snNatCeilDiv (Nat.mul h40 sb.w.w4) sb.w.w0)) (snNatCeilDiv (Nat.mul h50 sb.w.w5) sb.w.w0))
    let off1 : Nat := Bool.casesOn sb.a.a1 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 sb.w.w0) sb.w.w1) (snNatCeilDiv (Nat.mul h21 sb.w.w2) sb.w.w1)) (snNatCeilDiv (Nat.mul h31 sb.w.w3) sb.w.w1)) (snNatCeilDiv (Nat.mul h41 sb.w.w4) sb.w.w1)) (snNatCeilDiv (Nat.mul h51 sb.w.w5) sb.w.w1))
    let off2 : Nat := Bool.casesOn sb.a.a2 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h20 sb.w.w0) sb.w.w2) (snNatCeilDiv (Nat.mul h21 sb.w.w1) sb.w.w2)) (snNatCeilDiv (Nat.mul h32 sb.w.w3) sb.w.w2)) (snNatCeilDiv (Nat.mul h42 sb.w.w4) sb.w.w2)) (snNatCeilDiv (Nat.mul h52 sb.w.w5) sb.w.w2))
    let off3 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h30 sb.w.w0) sb.w.w3) (snNatCeilDiv (Nat.mul h31 sb.w.w1) sb.w.w3)) (snNatCeilDiv (Nat.mul h32 sb.w.w2) sb.w.w3)) (snNatCeilDiv (Nat.mul h43 sb.w.w4) sb.w.w3)) (snNatCeilDiv (Nat.mul h53 sb.w.w5) sb.w.w3))
    let off4 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h40 sb.w.w0) sb.w.w4) (snNatCeilDiv (Nat.mul h41 sb.w.w1) sb.w.w4)) (snNatCeilDiv (Nat.mul h42 sb.w.w2) sb.w.w4)) (snNatCeilDiv (Nat.mul h43 sb.w.w3) sb.w.w4)) (snNatCeilDiv (Nat.mul h54 sb.w.w5) sb.w.w4))
    let off5 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h50 sb.w.w0) sb.w.w5) (snNatCeilDiv (Nat.mul h51 sb.w.w1) sb.w.w5)) (snNatCeilDiv (Nat.mul h52 sb.w.w2) sb.w.w5)) (snNatCeilDiv (Nat.mul h53 sb.w.w3) sb.w.w5)) (snNatCeilDiv (Nat.mul h54 sb.w.w4) sb.w.w5))
    let c0 := sQuadCostOne sb.a.a0 sb.w.w0 g.p0 r012.e00 off0
    let c1 := sQuadCostOne sb.a.a1 sb.w.w1 g.p1 r012.e11 off1
    let c2 := sQuadCostOne sb.a.a2 sb.w.w2 g.p2 r012.e22 off2
    let c3 := sQuadCostOne sb.a.a3 sb.w.w3 g.p3 r3.e33 off3
    let c4 := sQuadCostOne sb.a.a4 sb.w.w4 g.p4 r4.e44 off4
    let c5 := sQuadCostOne sb.a.a5 sb.w.w5 g.p5 r5.e55 off5
    have hlt := signedQuadCost_lt c0 c1 c2 c3 c4 c5 vLo hok
    have haddN : ∀ x y : Nat, Nat.add x y = x + y := fun _ _ => rfl
    have hc0 : snToInt c0 = pQuadCostCoord56 fb (sJetToFlatJet6 root) 0 := by
      rw [sQuadCostOne_eq]; unfold pQuadCostCoord56; try dsimp only
      rw [show fb.getA 0 = sb.a.a0 from flatBox_active hm 0, show fb.getW 0 = (sb.w.w0 : Int) from flatBox_width hm 0]; change _ = if !sb.a.a0 then 0 else _
      cases ha0 : sb.a.a0
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw0 := hm.hw0 ha0
        have hoff : (Nat.cast off0 : Int) =
            (List.finRange 6).foldl (fun acc j =>
              if j == (0 : Fin 6) || !fb.getA j then acc
              else acc + fCeilDiv (fIabs ((sJetToFlatJet6 root).getE 0 j) * fb.getW j) (sb.w.w0 : Int)) 0 := by
          rw [foldl_fin6_off0]
          simp only [off0, h10, h20, h30, h40, h50, ha0, haddN, Int.natCast_add]
          rw [off_term_nat_eq sb.a.a1 _ _ _ hw0,
              off_term_nat_eq sb.a.a2 _ _ _ hw0,
              off_term_nat_eq sb.a.a3 _ _ _ hw0,
              off_term_nat_eq sb.a.a4 _ _ _ hw0,
              off_term_nat_eq sb.a.a5 _ _ _ hw0]
          simp only [siAbsK_int_eq, flatBox_active hm 1, flatBox_active hm 2, flatBox_active hm 3, flatBox_active hm 4, flatBox_active hm 5,
            flatBox_width hm 1, flatBox_width hm 2, flatBox_width hm 3, flatBox_width hm 4, flatBox_width hm 5,
            sJetE_01, sJetE_02, sJetE_03, sJetE_04, sJetE_05]
          rfl
        simp only [FlatJet6.getG, ← hg0, sJetE_00, ← hoff]; rfl
    have hc1 : snToInt c1 = pQuadCostCoord56 fb (sJetToFlatJet6 root) 1 := by
      rw [sQuadCostOne_eq]; unfold pQuadCostCoord56; try dsimp only
      rw [show fb.getA 1 = sb.a.a1 from flatBox_active hm 1, show fb.getW 1 = (sb.w.w1 : Int) from flatBox_width hm 1]; change _ = if !sb.a.a1 then 0 else _
      cases ha1 : sb.a.a1
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw1 := hm.hw1 ha1
        have hoff : (Nat.cast off1 : Int) =
            (List.finRange 6).foldl (fun acc j =>
              if j == (1 : Fin 6) || !fb.getA j then acc
              else acc + fCeilDiv (fIabs ((sJetToFlatJet6 root).getE 1 j) * fb.getW j) (sb.w.w1 : Int)) 0 := by
          rw [foldl_fin6_off1]
          simp only [off1, h10, h21, h31, h41, h51, ha1, haddN, Int.natCast_add]
          rw [off_term_nat_eq sb.a.a0 _ _ _ hw1,
              off_term_nat_eq sb.a.a2 _ _ _ hw1,
              off_term_nat_eq sb.a.a3 _ _ _ hw1,
              off_term_nat_eq sb.a.a4 _ _ _ hw1,
              off_term_nat_eq sb.a.a5 _ _ _ hw1]
          simp only [siAbsK_int_eq, flatBox_active hm 0, flatBox_active hm 2, flatBox_active hm 3, flatBox_active hm 4, flatBox_active hm 5,
            flatBox_width hm 0, flatBox_width hm 2, flatBox_width hm 3, flatBox_width hm 4, flatBox_width hm 5,
            sJetE_10, sJetE_12, sJetE_13, sJetE_14, sJetE_15]
          rfl
        simp only [FlatJet6.getG, ← hg1, sJetE_11, ← hoff]; rfl
    have hc2 : snToInt c2 = pQuadCostCoord56 fb (sJetToFlatJet6 root) 2 := by
      rw [sQuadCostOne_eq]; unfold pQuadCostCoord56; try dsimp only
      rw [show fb.getA 2 = sb.a.a2 from flatBox_active hm 2, show fb.getW 2 = (sb.w.w2 : Int) from flatBox_width hm 2]; change _ = if !sb.a.a2 then 0 else _
      cases ha2 : sb.a.a2
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw2 := hm.hw2 ha2
        have hoff : (Nat.cast off2 : Int) =
            (List.finRange 6).foldl (fun acc j =>
              if j == (2 : Fin 6) || !fb.getA j then acc
              else acc + fCeilDiv (fIabs ((sJetToFlatJet6 root).getE 2 j) * fb.getW j) (sb.w.w2 : Int)) 0 := by
          rw [foldl_fin6_off2]
          simp only [off2, h20, h21, h32, h42, h52, ha2, haddN, Int.natCast_add]
          rw [off_term_nat_eq sb.a.a0 _ _ _ hw2,
              off_term_nat_eq sb.a.a1 _ _ _ hw2,
              off_term_nat_eq sb.a.a3 _ _ _ hw2,
              off_term_nat_eq sb.a.a4 _ _ _ hw2,
              off_term_nat_eq sb.a.a5 _ _ _ hw2]
          simp only [siAbsK_int_eq, flatBox_active hm 0, flatBox_active hm 1, flatBox_active hm 3, flatBox_active hm 4, flatBox_active hm 5,
            flatBox_width hm 0, flatBox_width hm 1, flatBox_width hm 3, flatBox_width hm 4, flatBox_width hm 5,
            sJetE_20, sJetE_21, sJetE_23, sJetE_24, sJetE_25]
          rfl
        simp only [FlatJet6.getG, ← hg2, sJetE_22, ← hoff]; rfl
    have hc3 : snToInt c3 = pQuadCostCoord56 fb (sJetToFlatJet6 root) 3 := by
      rw [sQuadCostOne_eq]; unfold pQuadCostCoord56; try dsimp only
      rw [show fb.getA 3 = sb.a.a3 from flatBox_active hm 3, show fb.getW 3 = (sb.w.w3 : Int) from flatBox_width hm 3]; change _ = if !sb.a.a3 then 0 else _
      cases ha3 : sb.a.a3
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw3 := hm.hw3 ha3
        have hoff : (Nat.cast off3 : Int) =
            (List.finRange 6).foldl (fun acc j =>
              if j == (3 : Fin 6) || !fb.getA j then acc
              else acc + fCeilDiv (fIabs ((sJetToFlatJet6 root).getE 3 j) * fb.getW j) (sb.w.w3 : Int)) 0 := by
          rw [foldl_fin6_off3]
          simp only [off3, h30, h31, h32, h43, h53, ha3, haddN, Int.natCast_add]
          rw [off_term_nat_eq sb.a.a0 _ _ _ hw3,
              off_term_nat_eq sb.a.a1 _ _ _ hw3,
              off_term_nat_eq sb.a.a2 _ _ _ hw3,
              off_term_nat_eq sb.a.a4 _ _ _ hw3,
              off_term_nat_eq sb.a.a5 _ _ _ hw3]
          simp only [siAbsK_int_eq, flatBox_active hm 0, flatBox_active hm 1, flatBox_active hm 2, flatBox_active hm 4, flatBox_active hm 5,
            flatBox_width hm 0, flatBox_width hm 1, flatBox_width hm 2, flatBox_width hm 4, flatBox_width hm 5,
            sJetE_30, sJetE_31, sJetE_32, sJetE_34, sJetE_35]
          rfl
        simp only [FlatJet6.getG, ← hg3, sJetE_33, ← hoff]; rfl
    have hc4 : snToInt c4 = pQuadCostCoord56 fb (sJetToFlatJet6 root) 4 := by
      rw [sQuadCostOne_eq]; unfold pQuadCostCoord56; try dsimp only
      rw [show fb.getA 4 = sb.a.a4 from flatBox_active hm 4, show fb.getW 4 = (sb.w.w4 : Int) from flatBox_width hm 4]; change _ = if !sb.a.a4 then 0 else _
      cases ha4 : sb.a.a4
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw4 := hm.hw4 ha4
        have hoff : (Nat.cast off4 : Int) =
            (List.finRange 6).foldl (fun acc j =>
              if j == (4 : Fin 6) || !fb.getA j then acc
              else acc + fCeilDiv (fIabs ((sJetToFlatJet6 root).getE 4 j) * fb.getW j) (sb.w.w4 : Int)) 0 := by
          rw [foldl_fin6_off4]
          simp only [off4, h40, h41, h42, h43, h54, ha4, haddN, Int.natCast_add]
          rw [off_term_nat_eq sb.a.a0 _ _ _ hw4,
              off_term_nat_eq sb.a.a1 _ _ _ hw4,
              off_term_nat_eq sb.a.a2 _ _ _ hw4,
              off_term_nat_eq sb.a.a3 _ _ _ hw4,
              off_term_nat_eq sb.a.a5 _ _ _ hw4]
          simp only [siAbsK_int_eq, flatBox_active hm 0, flatBox_active hm 1, flatBox_active hm 2, flatBox_active hm 3, flatBox_active hm 5,
            flatBox_width hm 0, flatBox_width hm 1, flatBox_width hm 2, flatBox_width hm 3, flatBox_width hm 5,
            sJetE_40, sJetE_41, sJetE_42, sJetE_43, sJetE_45]
          rfl
        simp only [FlatJet6.getG, ← hg4, sJetE_44, ← hoff]; rfl
    have hc5 : snToInt c5 = pQuadCostCoord56 fb (sJetToFlatJet6 root) 5 := by
      rw [sQuadCostOne_eq]; unfold pQuadCostCoord56; try dsimp only
      rw [show fb.getA 5 = sb.a.a5 from flatBox_active hm 5, show fb.getW 5 = (sb.w.w5 : Int) from flatBox_width hm 5]; change _ = if !sb.a.a5 then 0 else _
      cases ha5 : sb.a.a5
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hw5 := hm.hw5 ha5
        have hoff : (Nat.cast off5 : Int) =
            (List.finRange 6).foldl (fun acc j =>
              if j == (5 : Fin 6) || !fb.getA j then acc
              else acc + fCeilDiv (fIabs ((sJetToFlatJet6 root).getE 5 j) * fb.getW j) (sb.w.w5 : Int)) 0 := by
          rw [foldl_fin6_off5]
          simp only [off5, h50, h51, h52, h53, h54, ha5, haddN, Int.natCast_add]
          rw [off_term_nat_eq sb.a.a0 _ _ _ hw5,
              off_term_nat_eq sb.a.a1 _ _ _ hw5,
              off_term_nat_eq sb.a.a2 _ _ _ hw5,
              off_term_nat_eq sb.a.a3 _ _ _ hw5,
              off_term_nat_eq sb.a.a4 _ _ _ hw5]
          simp only [siAbsK_int_eq, flatBox_active hm 0, flatBox_active hm 1, flatBox_active hm 2, flatBox_active hm 3, flatBox_active hm 4,
            flatBox_width hm 0, flatBox_width hm 1, flatBox_width hm 2, flatBox_width hm 3, flatBox_width hm 4,
            sJetE_50, sJetE_51, sJetE_52, sJetE_53, sJetE_54]
          rfl
        simp only [FlatJet6.getG, ← hg5, sJetE_55, ← hoff]; rfl
    unfold pCheckQuadCert56
    rw [foldl_fin6, hvlo, decide_eq_true_iff, ← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
    exact hlt

theorem sCheckQuadCert56_imp {b : CBox6} {root : SJet56}
    (hv : boxValidB b.lo b.hi = true)
    (hok : sCheckQuadCert56 (mkSBox56 b) root = true) :
    pCheckQuadCert56 (mkFlatBox56 b) (sJetToFlatJet6 root) = true :=
  sCheckQuadCert56_imp_aux (mkSBox56 b) (mkFlatBox56 b) (mkSBox56_matches_mkFlatBox56 hv) root hok

/-! ## 4. `sCheckMonoDir56_spec` -/

private theorem sCheckMonoDir56_core (act : Bool) (p : SI) (toHi : Bool)
    (hok : Bool.casesOn act false
      (Bool.casesOn toHi
        (SI.casesOn p true (fun _ _ => true) (fun a _ => Nat.beq a Nat.zero) (fun a _ => Nat.beq a Nat.zero))
        (SI.casesOn p true (fun _ b => Nat.beq b Nat.zero) (fun _ _ => true) (fun _ b => Nat.beq b Nat.zero))) = true) :
    act = true ∧ (toHi = true → (siToFQI p).hi ≤ 0) ∧ (toHi = false → 0 ≤ (siToFQI p).lo) := by
  cases act with
  | false => cases hok
  | true =>
    refine ⟨rfl, ?_, ?_⟩
    · intro hhi; subst hhi; dsimp only at hok
      cases p with
      | zero => simp [siToFQI, fqiZero]
      | neg _ _ => simp [siToFQI, int_negOfNat_eq]
      | pos _ b =>
        dsimp only at hok; have hb := nat_beq_true hok
        simp [siToFQI, hb]
      | mix _ b =>
        dsimp only at hok; have hb := nat_beq_true hok
        simp [siToFQI, hb]
    · intro hlo; subst hlo; dsimp only at hok
      cases p with
      | zero => simp [siToFQI, fqiZero]
      | pos _ _ => simp [siToFQI, Int.ofNat_eq_natCast]
      | neg a _ =>
        dsimp only at hok; have ha := nat_beq_true hok
        simp [siToFQI, int_negOfNat_eq, ha]
      | mix a _ =>
        dsimp only at hok; have ha := nat_beq_true hok
        simp [siToFQI, int_negOfNat_eq, ha]

theorem sCheckMonoDir56_spec (box : SBox56) (root : SJet56) (dim : Fin 6) (toHi : Bool)
    (hok : sCheckMonoDir56 box root dim toHi = true) :
    (match dim.val with
      | 0 => box.a.a0 | 1 => box.a.a1 | 2 => box.a.a2
      | 3 => box.a.a3 | 4 => box.a.a4 | _ => box.a.a5) = true ∧
    let p := match dim.val with
      | 0 => (sPB56 box root).p0 | 1 => (sPB56 box root).p1 | 2 => (sPB56 box root).p2
      | 3 => (sPB56 box root).p3 | 4 => (sPB56 box root).p4 | _ => (sPB56 box root).p5
    (toHi = true → (siToFQI p).hi ≤ 0) ∧
    (toHi = false → 0 ≤ (siToFQI p).lo) :=
  by
    rcases dim with ⟨d, hd⟩
    unfold sCheckMonoDir56 at hok
    simp only [bool_casesOn_ble, bool_casesOn_beq] at hok
    rcases d with _ | _ | _ | _ | _ | _ | d'
    · exact sCheckMonoDir56_core box.a.a0 (sPB56 box root).p0 toHi hok
    · exact sCheckMonoDir56_core box.a.a1 (sPB56 box root).p1 toHi hok
    · exact sCheckMonoDir56_core box.a.a2 (sPB56 box root).p2 toHi hok
    · exact sCheckMonoDir56_core box.a.a3 (sPB56 box root).p3 toHi hok
    · exact sCheckMonoDir56_core box.a.a4 (sPB56 box root).p4 toHi hok
    · exact sCheckMonoDir56_core box.a.a5 (sPB56 box root).p5 toHi hok
    · omega

end Kepler.Nli.Engines.LpCompact
