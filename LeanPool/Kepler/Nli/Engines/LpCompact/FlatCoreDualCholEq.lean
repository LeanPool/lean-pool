/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreDualCholEq — Zero-Mathlib Soundness Bridge for `sCheckDualChol56`.

Proves `sCheckDualChol56_imp`: `sCheckDualChol56 (mkSBox56 b) root lam = true` implies
`∃ L D y, verifyDualCholWitness56 (mkFlatBox56 b) (sJetToFlatJet6 root) lam L D y = true`,
directly feeding `FlatCoreSound.verifyDualCholWitness56_pos` without proving any property
of the Cholesky factorization step.

STRICT ZERO-MATHLIB MODULE (pure `Init`).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreNatLeafEq

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB)


/-! ## 5. `sCheckDualChol56_imp` -/

private theorem siValid_of_fqi_le {I : SI} (h : (siToFQI I).lo ≤ (siToFQI I).hi) : siValid I := by
  cases I <;> simp [siToFQI, siValid, int_negOfNat_eq] at h ⊢ <;> omega

private theorem snToPosNat?_some {x : SN} {n : Nat} (h : snToPosNat? x = some n) : 0 < n := by
  cases x with
  | neg _ => cases h
  | pos m =>
    unfold snToPosNat? at h; dsimp only at h
    cases hb : Nat.beq m 0 with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h; cases h
      have hne := nat_beq_false hb; omega

private theorem int_ediv_eq_div (a b : Int) : a.ediv b = a / b := rfl

private theorem pFloorDiv_mul_cholSL56 (z : Int) :
    pFloorDiv (z * cholSL56) pS56 = pFloorDiv z cholSL56 := by
  unfold pFloorDiv cholSL56 pS56
  simp only [int_ediv_eq_div]
  have h1 := Int.mul_ediv_add_emod z 268435456
  have h2 := Int.emod_nonneg z (by decide : (268435456 : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos z (by decide : (0 : Int) < 268435456)
  have h4 := Int.mul_ediv_add_emod (z * 268435456) 72057594037927936
  have h5 := Int.emod_nonneg (z * 268435456) (by decide : (72057594037927936 : Int) ≠ 0)
  have h6 := Int.emod_lt_of_pos (z * 268435456) (by decide : (0 : Int) < 72057594037927936)
  omega

private theorem fCeilDiv_mul_cholSL56 (z : Int) :
    fCeilDiv (z * cholSL56) pS56 = fCeilDiv z cholSL56 := by
  unfold fCeilDiv cholSL56 pS56
  simp only [int_ediv_eq_div]
  have h1 := Int.mul_ediv_add_emod (z + 268435456 - 1) 268435456
  have h2 := Int.emod_nonneg (z + 268435456 - 1) (by decide : (268435456 : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos (z + 268435456 - 1) (by decide : (0 : Int) < 268435456)
  have h4 := Int.mul_ediv_add_emod (z * 268435456 + 72057594037927936 - 1) 72057594037927936
  have h5 := Int.emod_nonneg (z * 268435456 + 72057594037927936 - 1) (by decide : (72057594037927936 : Int) ≠ 0)
  have h6 := Int.emod_lt_of_pos (z * 268435456 + 72057594037927936 - 1) (by decide : (0 : Int) < 72057594037927936)
  omega

private theorem fCeilDiv_cholSL56_sq_mul (d : Int) :
    fCeilDiv (cholSL56 * cholSL56 * d) pS56 = d := by
  unfold fCeilDiv cholSL56 pS56
  simp only [int_ediv_eq_div]
  have h1 := Int.mul_ediv_add_emod (268435456 * 268435456 * d + 72057594037927936 - 1) 72057594037927936
  have h2 := Int.emod_nonneg (268435456 * 268435456 * d + 72057594037927936 - 1) (by decide : (72057594037927936 : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos (268435456 * 268435456 * d + 72057594037927936 - 1) (by decide : (0 : Int) < 72057594037927936)
  omega

private theorem pFloorDiv_cholSL56_mul (y : Int) :
    pFloorDiv (cholSL56 * y) cholSL56 = y := by
  unfold pFloorDiv cholSL56
  simp only [int_ediv_eq_div]
  have h1 := Int.mul_ediv_add_emod (268435456 * y) 268435456
  have h2 := Int.emod_nonneg (268435456 * y) (by decide : (268435456 : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos (268435456 * y) (by decide : (0 : Int) < 268435456)
  omega

private theorem fCeilDiv_cholSL56_mul (y : Int) :
    fCeilDiv (cholSL56 * y) cholSL56 = y := by
  unfold fCeilDiv cholSL56
  simp only [int_ediv_eq_div]
  have h1 := Int.mul_ediv_add_emod (268435456 * y + 268435456 - 1) 268435456
  have h2 := Int.emod_nonneg (268435456 * y + 268435456 - 1) (by decide : (268435456 : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos (268435456 * y + 268435456 - 1) (by decide : (0 : Int) < 268435456)
  omega

private theorem snAbs_sq_int (x : SN) :
    ((Nat.mul (snAbs x) (snAbs x) : Nat) : Int) = snToInt x * snToInt x := by
  cases x with
  | pos n =>
    dsimp only [snAbs, snToInt]
    exact Int.natCast_mul n n
  | neg n =>
    dsimp only [snAbs, snToInt]
    rw [show Nat.mul n n = n * n from rfl, Int.natCast_mul, Int.neg_mul_neg]

private theorem sqC_int_eq (l : SN) (d : Nat) :
    (snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d) : Int) =
      fCeilDiv (snToInt l * snToInt l * (d : Int)) pS56 := by
  rw [snNatCeilShift56_eq]
  have h : ((Nat.mul (Nat.mul (snAbs l) (snAbs l)) d : Nat) : Int) = snToInt l * snToInt l * (d : Int) := by
    rw [show Nat.mul (Nat.mul (snAbs l) (snAbs l)) d = Nat.mul (snAbs l) (snAbs l) * d from rfl,
        Int.natCast_mul, snAbs_sq_int]
  rw [h]

private theorem sqC_opt_eq (act : Bool) (l : SN) (d : Nat) :
    ((Bool.casesOn act Nat.zero (snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d)) : Nat) : Int) =
      if act = true then fCeilDiv (snToInt l * snToInt l * (d : Int)) pS56 else 0 := by
  cases act with
  | false => rfl
  | true => exact sqC_int_eq l d

private theorem fcT_int_eq (a b : SN) (d : Nat) :
    snToInt (snFloorCeil56 (snMulNat (snMul a b) d)).1 = pFloorDiv (snToInt a * snToInt b * (d : Int)) pS56 ∧
    snToInt (snFloorCeil56 (snMulNat (snMul a b) d)).2 = fCeilDiv (snToInt a * snToInt b * (d : Int)) pS56 := by
  have h := snFloorCeil56_eq (snMulNat (snMul a b) d)
  rw [snToInt_mulNat, snToInt_mul] at h
  exact h

private theorem fcL_int_eq (a : SN) (d : Nat) :
    snToInt (snFloorCeil28 (snMulNat a d)).1 = pFloorDiv (snToInt a * cholSL56 * (d : Int)) pS56 ∧
    snToInt (snFloorCeil28 (snMulNat a d)).2 = fCeilDiv (snToInt a * cholSL56 * (d : Int)) pS56 := by
  have h := snFloorCeil28_eq (snMulNat a d)
  rw [snToInt_mulNat] at h
  have hc : snToInt a * cholSL56 * (d : Int) = (snToInt a * (d : Int)) * cholSL56 := by
    rw [Int.mul_assoc, Int.mul_comm cholSL56 (d : Int), ← Int.mul_assoc]
  rw [hc, pFloorDiv_mul_cholSL56, fCeilDiv_mul_cholSL56]
  exact h

private theorem cholOff_term_eq (actj : Bool) (r : Nat) (rj : Int) (wj wi : Nat)
    (hwi : 0 < wi) (h0 : actj = false → r = 0) (h1 : actj = true → (r : Int) = rj) :
    (snNatCeilDiv (Nat.mul r wj) wi : Int) =
      if !actj then 0 else fCeilDiv (rj * (wj : Int)) (wi : Int) := by
  cases actj with
  | false =>
    rw [h0 rfl]; simp [snNatCeilDiv]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [snNatCeilDiv_eq _ _ hwi]
    have hm : ((Nat.mul r wj : Nat) : Int) = (r : Int) * (wj : Int) := Int.natCast_mul r wj
    rw [hm, h1 rfl]

private theorem foldl_fin6_le0 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc k => if k.val ≤ 0 && act k then acc + f k else acc) 0 =
      if act 0 then f 0 else 0 := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
  cases act 0 <;> simp

private theorem foldl_fin6_le1 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc k => if k.val ≤ 1 && act k then acc + f k else acc) 0 =
      (if act 0 then f 0 else 0) + (if act 1 then f 1 else 0) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
  cases act 0 <;> cases act 1 <;> simp

private theorem foldl_fin6_le2 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc k => if k.val ≤ 2 && act k then acc + f k else acc) 0 =
      ((if act 0 then f 0 else 0) + (if act 1 then f 1 else 0)) + (if act 2 then f 2 else 0) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
  cases act 0 <;> cases act 1 <;> cases act 2 <;> simp

private theorem foldl_fin6_le3 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc k => if k.val ≤ 3 && act k then acc + f k else acc) 0 =
      (((if act 0 then f 0 else 0) + (if act 1 then f 1 else 0)) + (if act 2 then f 2 else 0)) +
        (if act 3 then f 3 else 0) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
  cases act 0 <;> cases act 1 <;> cases act 2 <;> cases act 3 <;> simp

private theorem foldl_fin6_le4 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc k => if k.val ≤ 4 && act k then acc + f k else acc) 0 =
      ((((if act 0 then f 0 else 0) + (if act 1 then f 1 else 0)) + (if act 2 then f 2 else 0)) +
        (if act 3 then f 3 else 0)) + (if act 4 then f 4 else 0) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
  cases act 0 <;> cases act 1 <;> cases act 2 <;> cases act 3 <;> cases act 4 <;> simp

private theorem foldl_fin6_le5 (act : Fin 6 → Bool) (f : Fin 6 → Int) :
    (List.finRange 6).foldl (fun acc k => if k.val ≤ 5 && act k then acc + f k else acc) 0 =
      (((((if act 0 then f 0 else 0) + (if act 1 then f 1 else 0)) + (if act 2 then f 2 else 0)) +
        (if act 3 then f 3 else 0)) + (if act 4 then f 4 else 0)) + (if act 5 then f 5 else 0) := by
  rw [finRange6_eq]; dsimp only [List.foldl]
  simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
    show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
  cases act 0 <;> cases act 1 <;> cases act 2 <;> cases act 3 <;> cases act 4 <;> cases act 5 <;> simp

private theorem all_fin6_dPos (act : Fin 6 → Bool) (D : Fin 6 → Int)
    (h0 : 0 < D 0) (h1 : 0 < D 1) (h2 : 0 < D 2) (h3 : 0 < D 3) (h4 : 0 < D 4) (h5 : 0 < D 5) :
    (List.finRange 6).all (fun k => !act k || decide (0 < D k)) = true := by
  rw [finRange6_eq]
  simp only [List.all, h0, h1, h2, h3, h4, h5, decide_true, Bool.or_true, Bool.and_self]

private def snWitnessL (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN) :
    Fin 6 → Fin 6 → Int := fun i k =>
  if k == i then cholSL56
  else match i.val, k.val with
    | 1, 0 => snToInt l10
    | 2, 0 => snToInt l20 | 2, 1 => snToInt l21
    | 3, 0 => snToInt l30 | 3, 1 => snToInt l31 | 3, 2 => snToInt l32
    | 4, 0 => snToInt l40 | 4, 1 => snToInt l41 | 4, 2 => snToInt l42 | 4, 3 => snToInt l43
    | 5, 0 => snToInt l50 | 5, 1 => snToInt l51 | 5, 2 => snToInt l52 | 5, 3 => snToInt l53 | 5, 4 => snToInt l54
    | _, _ => 0

private theorem snWitnessL_diag (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN) (i : Fin 6) :
    snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 i i = cholSL56 := by
  simp [snWitnessL]

private def snWitnessD (d0 d1 d2 d3 d4 d5 : Nat) : Fin 6 → Int
  | ⟨0, _⟩ => (d0 : Int) | ⟨1, _⟩ => (d1 : Int) | ⟨2, _⟩ => (d2 : Int)
  | ⟨3, _⟩ => (d3 : Int) | ⟨4, _⟩ => (d4 : Int) | ⟨5, _⟩ => (d5 : Int)

private def snWitnessY (g0 y1 y2 y3 y4 y5 : SN) : Fin 6 → Int
  | ⟨0, _⟩ => snToInt g0 | ⟨1, _⟩ => snToInt y1 | ⟨2, _⟩ => snToInt y2
  | ⟨3, _⟩ => snToInt y3 | ⟨4, _⟩ => snToInt y4 | ⟨5, _⟩ => snToInt y5

private def cholPairRes (fb : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i j : Fin 6) : Int :=
  max 0 (max
    (cholHMid_56 root i j - (List.finRange 6).foldl (fun a k =>
      if k.val ≤ min i.val j.val && fb.getA k then a + pFloorDiv (L i k * L j k * D k) pS56 else a) 0)
    ((List.finRange 6).foldl (fun a k =>
      if k.val ≤ min i.val j.val && fb.getA k then a + fCeilDiv (L i k * L j k * D k) pS56 else a) 0 -
      cholHMid_56 root i j))

private theorem sJetToFlatJet6_getE_symm (r : SJet56) (i j : Fin 6) :
    (sJetToFlatJet6 r).getE j i = (sJetToFlatJet6 r).getE i j := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  rcases iv with _ | _ | _ | _ | _ | _ | k
  · rcases jv with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
  · rcases jv with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
  · rcases jv with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
  · rcases jv with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
  · rcases jv with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
  · rcases jv with _ | _ | _ | _ | _ | _ | m <;> first | rfl | omega
  · omega

private theorem cholPairRes_symm (fb : FlatBox56) (r : SJet56)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i j : Fin 6) :
    cholPairRes fb (sJetToFlatJet6 r) L D j i = cholPairRes fb (sJetToFlatJet6 r) L D i j := by
  unfold cholPairRes cholHMid_56
  rw [Nat.min_comm, sJetToFlatJet6_getE_symm]
  have hmul : ∀ k : Fin 6, L j k * L i k * D k = L i k * L j k * D k := fun k => by
    rw [Int.mul_comm (L j k) (L i k)]
  simp only [hmul]

private theorem cholRes_j0 (fb : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6)
    (_hi : fb.getA i = true) (h0 : fb.getA 0 = true)
    (ai0 li0 : SN) (d0 : Nat)
    (hai : snToInt ai0 = cholHMid_56 root i 0)
    (hL0 : L i 0 = snToInt li0) (hL00 : L 0 0 = cholSL56) (hD0 : D 0 = (d0 : Int)) :
    (let (lo, hi) := snFloorCeil28 (snMulNat li0 d0); snBracketRes ai0 lo hi : Int) =
      cholPairRes fb root L D i 0 := by
  unfold cholPairRes
  have hmin : min i.val (0 : Fin 6).val = 0 := Nat.min_zero _
  rw [hmin, foldl_fin6_le0, foldl_fin6_le0, h0]
  simp only [↓reduceIte]
  rw [hL0, hL00, hD0, ← hai]
  have hfc := fcL_int_eq li0 d0
  rw [snToInt_bracketRes, hfc.1, hfc.2]

private theorem cholRes_j1 (fb : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) (hgt : 1 ≤ i.val)
    (_hi : fb.getA i = true) (h1 : fb.getA 1 = true)
    (ai1 li0 l10 li1 : SN) (d0 d1 : Nat)
    (hai : snToInt ai1 = cholHMid_56 root i 1)
    (hLi0 : L i 0 = snToInt li0) (hL10 : L 1 0 = snToInt l10) (hD0 : D 0 = (d0 : Int))
    (hLi1 : L i 1 = snToInt li1) (hL11 : L 1 1 = cholSL56) (hD1 : D 1 = (d1 : Int)) :
    (let p0 : SN × SN := Bool.casesOn (fb.getA 0) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul li0 l10) d0))
     let p1 := snFloorCeil28 (snMulNat li1 d1)
     snBracketRes ai1 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2) : Int) =
      cholPairRes fb root L D i 1 := by
  unfold cholPairRes
  have hmin : min i.val (1 : Fin 6).val = 1 := Nat.min_eq_right hgt
  rw [hmin, foldl_fin6_le1, foldl_fin6_le1, h1]
  simp only [↓reduceIte]
  rw [hLi0, hL10, hD0, hLi1, hL11, hD1, ← hai]
  have hfc0 := fcT_int_eq li0 l10 d0
  have hfc1 := fcL_int_eq li1 d1
  cases fb.getA 0 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, snToInt_bracketRes, snToInt_add, snToInt_zero, hfc0.1, hfc0.2, hfc1.1, hfc1.2]

private theorem cholRes_j2 (fb : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) (hgt : 2 ≤ i.val)
    (_hi : fb.getA i = true) (h2 : fb.getA 2 = true)
    (ai2 li0 l20 li1 l21 li2 : SN) (d0 d1 d2 : Nat)
    (hai : snToInt ai2 = cholHMid_56 root i 2)
    (hLi0 : L i 0 = snToInt li0) (hL20 : L 2 0 = snToInt l20) (hD0 : D 0 = (d0 : Int))
    (hLi1 : L i 1 = snToInt li1) (hL21 : L 2 1 = snToInt l21) (hD1 : D 1 = (d1 : Int))
    (hLi2 : L i 2 = snToInt li2) (hL22 : L 2 2 = cholSL56) (hD2 : D 2 = (d2 : Int)) :
    (let p0 : SN × SN := Bool.casesOn (fb.getA 0) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul li0 l20) d0))
     let p1 : SN × SN := Bool.casesOn (fb.getA 1) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul li1 l21) d1))
     let p2 := snFloorCeil28 (snMulNat li2 d2)
     snBracketRes ai2 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2) : Int) =
      cholPairRes fb root L D i 2 := by
  unfold cholPairRes
  have hmin : min i.val (2 : Fin 6).val = 2 := Nat.min_eq_right hgt
  rw [hmin, foldl_fin6_le2, foldl_fin6_le2, h2]
  simp only [↓reduceIte]
  rw [hLi0, hL20, hD0, hLi1, hL21, hD1, hLi2, hL22, hD2, ← hai]
  have hfc0 := fcT_int_eq li0 l20 d0
  have hfc1 := fcT_int_eq li1 l21 d1
  have hfc2 := fcL_int_eq li2 d2
  cases fb.getA 0 <;> cases fb.getA 1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, Int.add_zero, snToInt_bracketRes, snToInt_add, snToInt_zero,
      hfc0.1, hfc0.2, hfc1.1, hfc1.2, hfc2.1, hfc2.2]

private theorem cholRes_j3 (fb : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) (hgt : 3 ≤ i.val)
    (_hi : fb.getA i = true) (h3 : fb.getA 3 = true)
    (ai3 li0 l30 li1 l31 li2 l32 li3 : SN) (d0 d1 d2 d3 : Nat)
    (hai : snToInt ai3 = cholHMid_56 root i 3)
    (hLi0 : L i 0 = snToInt li0) (hL30 : L 3 0 = snToInt l30) (hD0 : D 0 = (d0 : Int))
    (hLi1 : L i 1 = snToInt li1) (hL31 : L 3 1 = snToInt l31) (hD1 : D 1 = (d1 : Int))
    (hLi2 : L i 2 = snToInt li2) (hL32 : L 3 2 = snToInt l32) (hD2 : D 2 = (d2 : Int))
    (hLi3 : L i 3 = snToInt li3) (hL33 : L 3 3 = cholSL56) (hD3 : D 3 = (d3 : Int)) :
    (let p0 : SN × SN := Bool.casesOn (fb.getA 0) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul li0 l30) d0))
     let p1 : SN × SN := Bool.casesOn (fb.getA 1) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul li1 l31) d1))
     let p2 : SN × SN := Bool.casesOn (fb.getA 2) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul li2 l32) d2))
     let p3 := snFloorCeil28 (snMulNat li3 d3)
     snBracketRes ai3 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2) : Int) =
      cholPairRes fb root L D i 3 := by
  unfold cholPairRes
  have hmin : min i.val (3 : Fin 6).val = 3 := Nat.min_eq_right hgt
  rw [hmin, foldl_fin6_le3, foldl_fin6_le3, h3]
  simp only [↓reduceIte]
  rw [hLi0, hL30, hD0, hLi1, hL31, hD1, hLi2, hL32, hD2, hLi3, hL33, hD3, ← hai]
  have hfc0 := fcT_int_eq li0 l30 d0
  have hfc1 := fcT_int_eq li1 l31 d1
  have hfc2 := fcT_int_eq li2 l32 d2
  have hfc3 := fcL_int_eq li3 d3
  cases fb.getA 0 <;> cases fb.getA 1 <;> cases fb.getA 2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, Int.add_zero, snToInt_bracketRes, snToInt_add, snToInt_zero,
      hfc0.1, hfc0.2, hfc1.1, hfc1.2, hfc2.1, hfc2.2, hfc3.1, hfc3.2]

private theorem cholRes_j4 (fb : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int)
    (_h5 : fb.getA 5 = true) (h4 : fb.getA 4 = true)
    (a54 l50 l40 l51 l41 l52 l42 l53 l43 l54 : SN) (d0 d1 d2 d3 d4 : Nat)
    (hai : snToInt a54 = cholHMid_56 root 5 4)
    (hL50 : L 5 0 = snToInt l50) (hL40 : L 4 0 = snToInt l40) (hD0 : D 0 = (d0 : Int))
    (hL51 : L 5 1 = snToInt l51) (hL41 : L 4 1 = snToInt l41) (hD1 : D 1 = (d1 : Int))
    (hL52 : L 5 2 = snToInt l52) (hL42 : L 4 2 = snToInt l42) (hD2 : D 2 = (d2 : Int))
    (hL53 : L 5 3 = snToInt l53) (hL43 : L 4 3 = snToInt l43) (hD3 : D 3 = (d3 : Int))
    (hL54 : L 5 4 = snToInt l54) (hL44 : L 4 4 = cholSL56) (hD4 : D 4 = (d4 : Int)) :
    (let p0 : SN × SN := Bool.casesOn (fb.getA 0) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul l50 l40) d0))
     let p1 : SN × SN := Bool.casesOn (fb.getA 1) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul l51 l41) d1))
     let p2 : SN × SN := Bool.casesOn (fb.getA 2) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul l52 l42) d2))
     let p3 : SN × SN := Bool.casesOn (fb.getA 3) (snZero, snZero) (snFloorCeil56 (snMulNat (snMul l53 l43) d3))
     let p4 := snFloorCeil28 (snMulNat l54 d4)
     snBracketRes a54 (snAdd (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) p4.1)
       (snAdd (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2) p4.2) : Int) =
      cholPairRes fb root L D 5 4 := by
  unfold cholPairRes
  have hmin : min (5 : Fin 6).val (4 : Fin 6).val = 4 := rfl
  rw [hmin, foldl_fin6_le4, foldl_fin6_le4, h4]
  simp only [↓reduceIte]
  rw [hL50, hL40, hD0, hL51, hL41, hD1, hL52, hL42, hD2, hL53, hL43, hD3, hL54, hL44, hD4, ← hai]
  have hfc0 := fcT_int_eq l50 l40 d0
  have hfc1 := fcT_int_eq l51 l41 d1
  have hfc2 := fcT_int_eq l52 l42 d2
  have hfc3 := fcT_int_eq l53 l43 d3
  have hfc4 := fcL_int_eq l54 d4
  cases fb.getA 0 <;> cases fb.getA 1 <;> cases fb.getA 2 <;> cases fb.getA 3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, Int.add_zero, snToInt_bracketRes, snToInt_add, snToInt_zero,
      hfc0.1, hfc0.2, hfc1.1, hfc1.2, hfc2.1, hfc2.2, hfc3.1, hfc3.2, hfc4.1, hfc4.2]

private theorem sCholLinearCosts_eq (sb : SBox56) (fb : FlatBox56) (hm : SBoxMatchesFlat sb fb) (root : SJet56)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
    (g0 g1 g2 g3 g4 g5 y1 y2 y3 y4 y5 : SN)
    (rg0 rg1 rg2 rg3 rg4 rg5 : Nat)
    (p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H p40L p40H p41L p41H p42L p42H p43L p43H p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H : SN)
    (hg0 : sb.a.a0 = true → snToInt g0 = cholG0_56 (sJetToFlatJet6 root) 0 ∧ (rg0 : Int) = cholRg_56 (sJetToFlatJet6 root) 0)
    (hg1 : sb.a.a1 = true → snToInt g1 = cholG0_56 (sJetToFlatJet6 root) 1 ∧ (rg1 : Int) = cholRg_56 (sJetToFlatJet6 root) 1)
    (hg2 : sb.a.a2 = true → snToInt g2 = cholG0_56 (sJetToFlatJet6 root) 2 ∧ (rg2 : Int) = cholRg_56 (sJetToFlatJet6 root) 2)
    (hg3 : sb.a.a3 = true → snToInt g3 = cholG0_56 (sJetToFlatJet6 root) 3 ∧ (rg3 : Int) = cholRg_56 (sJetToFlatJet6 root) 3)
    (hg4 : sb.a.a4 = true → snToInt g4 = cholG0_56 (sJetToFlatJet6 root) 4 ∧ (rg4 : Int) = cholRg_56 (sJetToFlatJet6 root) 4)
    (hg5 : sb.a.a5 = true → snToInt g5 = cholG0_56 (sJetToFlatJet6 root) 5 ∧ (rg5 : Int) = cholRg_56 (sJetToFlatJet6 root) 5)
    (hp10 : sb.a.a1 = true → (snToInt p10L = if sb.a.a0 then pFloorDiv (snToInt l10 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p10H = if sb.a.a0 then fCeilDiv (snToInt l10 * snToInt g0) cholSL56 else 0))
    (hp20 : sb.a.a2 = true → (snToInt p20L = if sb.a.a0 then pFloorDiv (snToInt l20 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p20H = if sb.a.a0 then fCeilDiv (snToInt l20 * snToInt g0) cholSL56 else 0))
    (hp21 : sb.a.a2 = true → (snToInt p21L = if sb.a.a1 then pFloorDiv (snToInt l21 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p21H = if sb.a.a1 then fCeilDiv (snToInt l21 * snToInt y1) cholSL56 else 0))
    (hp30 : sb.a.a3 = true → (snToInt p30L = if sb.a.a0 then pFloorDiv (snToInt l30 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p30H = if sb.a.a0 then fCeilDiv (snToInt l30 * snToInt g0) cholSL56 else 0))
    (hp31 : sb.a.a3 = true → (snToInt p31L = if sb.a.a1 then pFloorDiv (snToInt l31 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p31H = if sb.a.a1 then fCeilDiv (snToInt l31 * snToInt y1) cholSL56 else 0))
    (hp32 : sb.a.a3 = true → (snToInt p32L = if sb.a.a2 then pFloorDiv (snToInt l32 * snToInt y2) cholSL56 else 0) ∧
                             (snToInt p32H = if sb.a.a2 then fCeilDiv (snToInt l32 * snToInt y2) cholSL56 else 0))
    (hp40 : sb.a.a4 = true → (snToInt p40L = if sb.a.a0 then pFloorDiv (snToInt l40 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p40H = if sb.a.a0 then fCeilDiv (snToInt l40 * snToInt g0) cholSL56 else 0))
    (hp41 : sb.a.a4 = true → (snToInt p41L = if sb.a.a1 then pFloorDiv (snToInt l41 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p41H = if sb.a.a1 then fCeilDiv (snToInt l41 * snToInt y1) cholSL56 else 0))
    (hp42 : sb.a.a4 = true → (snToInt p42L = if sb.a.a2 then pFloorDiv (snToInt l42 * snToInt y2) cholSL56 else 0) ∧
                             (snToInt p42H = if sb.a.a2 then fCeilDiv (snToInt l42 * snToInt y2) cholSL56 else 0))
    (hp43 : sb.a.a4 = true → (snToInt p43L = if sb.a.a3 then pFloorDiv (snToInt l43 * snToInt y3) cholSL56 else 0) ∧
                             (snToInt p43H = if sb.a.a3 then fCeilDiv (snToInt l43 * snToInt y3) cholSL56 else 0))
    (hp50 : sb.a.a5 = true → (snToInt p50L = if sb.a.a0 then pFloorDiv (snToInt l50 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p50H = if sb.a.a0 then fCeilDiv (snToInt l50 * snToInt g0) cholSL56 else 0))
    (hp51 : sb.a.a5 = true → (snToInt p51L = if sb.a.a1 then pFloorDiv (snToInt l51 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p51H = if sb.a.a1 then fCeilDiv (snToInt l51 * snToInt y1) cholSL56 else 0))
    (hp52 : sb.a.a5 = true → (snToInt p52L = if sb.a.a2 then pFloorDiv (snToInt l52 * snToInt y2) cholSL56 else 0) ∧
                             (snToInt p52H = if sb.a.a2 then fCeilDiv (snToInt l52 * snToInt y2) cholSL56 else 0))
    (hp53 : sb.a.a5 = true → (snToInt p53L = if sb.a.a3 then pFloorDiv (snToInt l53 * snToInt y3) cholSL56 else 0) ∧
                             (snToInt p53H = if sb.a.a3 then fCeilDiv (snToInt l53 * snToInt y3) cholSL56 else 0))
    (hp54 : sb.a.a5 = true → (snToInt p54L = if sb.a.a4 then pFloorDiv (snToInt l54 * snToInt y4) cholSL56 else 0) ∧
                             (snToInt p54H = if sb.a.a4 then fCeilDiv (snToInt l54 * snToInt y4) cholSL56 else 0)) :
    let L := snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
    let y := snWitnessY g0 y1 y2 y3 y4 y5
    let lin0 : Nat := Bool.casesOn sb.a.a0 Nat.zero (snNatCeilShift56 (Nat.mul rg0 sb.w.w0))
    let lin1 : Nat := Bool.casesOn sb.a.a1 Nat.zero
      (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd p10L y1) (snAdd p10H y1)) rg1) sb.w.w1))
    let lin2 : Nat := Bool.casesOn sb.a.a2 Nat.zero
      (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd (snAdd p20L p21L) y2) (snAdd (snAdd p20H p21H) y2)) rg2) sb.w.w2))
    let lin3 : Nat := Bool.casesOn sb.a.a3 Nat.zero
      (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g3 (snAdd (snAdd (snAdd p30L p31L) p32L) y3) (snAdd (snAdd (snAdd p30H p31H) p32H) y3)) rg3) sb.w.w3))
    let lin4 : Nat := Bool.casesOn sb.a.a4 Nat.zero
      (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g4 (snAdd (snAdd (snAdd (snAdd p40L p41L) p42L) p43L) y4) (snAdd (snAdd (snAdd (snAdd p40H p41H) p42H) p43H) y4)) rg4) sb.w.w4))
    let lin5 : Nat := Bool.casesOn sb.a.a5 Nat.zero
      (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd p50L p51L) p52L) p53L) p54L) y5) (snAdd (snAdd (snAdd (snAdd (snAdd p50H p51H) p52H) p53H) p54H) y5)) rg5) sb.w.w5))
    (Nat.cast lin0 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 0 ∧
    (Nat.cast lin1 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 1 ∧
    (Nat.cast lin2 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 2 ∧
    (Nat.cast lin3 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 3 ∧
    (Nat.cast lin4 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 4 ∧
    (Nat.cast lin5 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 5 := by
  intro L y lin0 lin1 lin2 lin3 lin4 lin5
  have hfbA0 : fb.getA 0 = sb.a.a0 := hm.a0.symm
  have hfbA1 : fb.getA 1 = sb.a.a1 := hm.a1.symm
  have hfbA2 : fb.getA 2 = sb.a.a2 := hm.a2.symm
  have hfbA3 : fb.getA 3 = sb.a.a3 := hm.a3.symm
  have hfbA4 : fb.getA 4 = sb.a.a4 := hm.a4.symm
  have hfbA5 : fb.getA 5 = sb.a.a5 := hm.a5.symm
  have hfbW0 : fb.getW 0 = (sb.w.w0 : Int) := hm.w0.symm
  have hfbW1 : fb.getW 1 = (sb.w.w1 : Int) := hm.w1.symm
  have hfbW2 : fb.getW 2 = (sb.w.w2 : Int) := hm.w2.symm
  have hfbW3 : fb.getW 3 = (sb.w.w3 : Int) := hm.w3.symm
  have hfbW4 : fb.getW 4 = (sb.w.w4 : Int) := hm.w4.symm
  have hfbW5 : fb.getW 5 = (sb.w.w5 : Int) := hm.w5.symm
  have haddN : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmulN : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  have hlin0 : (Nat.cast lin0 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 0 := by
    unfold cholCostLinCoord56; rw [hfbA0, hfbW0]
    cases ha0 : sb.a.a0
    · simp [lin0, ha0]
    · simp only [lin0, ha0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (0 : Fin 6).val = 0 from rfl, foldl_fin6_le0, foldl_fin6_le0, hfbA0, ha0]
      simp only [↓reduceIte, L, y, snWitnessL_diag, snWitnessY]
      rw [pFloorDiv_cholSL56_mul, fCeilDiv_cholSL56_mul, (hg0 ha0).1, ← (hg0 ha0).2]
      rw [snNatCeilShift56_eq, hmulN, Int.natCast_mul]
      have hzero : max (0 : Int) (max (cholG0_56 (sJetToFlatJet6 root) 0 - cholG0_56 (sJetToFlatJet6 root) 0)
          (cholG0_56 (sJetToFlatJet6 root) 0 - cholG0_56 (sJetToFlatJet6 root) 0)) = 0 := by omega
      rw [hzero, Int.zero_add]
  have hlin1 : (Nat.cast lin1 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 1 := by
    unfold cholCostLinCoord56; rw [hfbA1, hfbW1]
    cases ha1 : sb.a.a1
    · simp [lin1, ha1]
    · simp only [lin1, ha1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (1 : Fin 6).val = 1 from rfl, foldl_fin6_le1, foldl_fin6_le1, hfbA0, hfbA1, ha1]
      simp only [↓reduceIte, L, y, snWitnessL_diag, snWitnessY, show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 1 0 = snToInt l10 from rfl]
      rw [pFloorDiv_cholSL56_mul, fCeilDiv_cholSL56_mul, snNatCeilShift56_eq,
          hmulN, haddN, Int.natCast_mul, Int.natCast_add, snToInt_bracketRes,
          snToInt_add, snToInt_add, (hp10 ha1).1, (hp10 ha1).2, (hg1 ha1).1, (hg1 ha1).2]
  have hlin2 : (Nat.cast lin2 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 2 := by
    unfold cholCostLinCoord56; rw [hfbA2, hfbW2]
    cases ha2 : sb.a.a2
    · simp [lin2, ha2]
    · simp only [lin2, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (2 : Fin 6).val = 2 from rfl, foldl_fin6_le2, foldl_fin6_le2, hfbA0, hfbA1, hfbA2, ha2]
      simp only [↓reduceIte, L, y, snWitnessL_diag, snWitnessY,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 2 0 = snToInt l20 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 2 1 = snToInt l21 from rfl]
      rw [pFloorDiv_cholSL56_mul, fCeilDiv_cholSL56_mul, snNatCeilShift56_eq,
          hmulN, haddN, Int.natCast_mul, Int.natCast_add, snToInt_bracketRes,
          snToInt_add, snToInt_add, snToInt_add, snToInt_add,
          (hp20 ha2).1, (hp20 ha2).2, (hp21 ha2).1, (hp21 ha2).2, (hg2 ha2).1, (hg2 ha2).2]
  have hlin3 : (Nat.cast lin3 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 3 := by
    unfold cholCostLinCoord56; rw [hfbA3, hfbW3]
    cases ha3 : sb.a.a3
    · simp [lin3, ha3]
    · simp only [lin3, ha3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (3 : Fin 6).val = 3 from rfl, foldl_fin6_le3, foldl_fin6_le3, hfbA0, hfbA1, hfbA2, hfbA3, ha3]
      simp only [↓reduceIte, L, y, snWitnessL_diag, snWitnessY,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 3 0 = snToInt l30 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 3 1 = snToInt l31 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 3 2 = snToInt l32 from rfl]
      rw [pFloorDiv_cholSL56_mul, fCeilDiv_cholSL56_mul, snNatCeilShift56_eq,
          hmulN, haddN, Int.natCast_mul, Int.natCast_add, snToInt_bracketRes,
          snToInt_add, snToInt_add, snToInt_add, snToInt_add, snToInt_add, snToInt_add,
          (hp30 ha3).1, (hp30 ha3).2, (hp31 ha3).1, (hp31 ha3).2, (hp32 ha3).1, (hp32 ha3).2,
          (hg3 ha3).1, (hg3 ha3).2]
  have hlin4 : (Nat.cast lin4 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 4 := by
    unfold cholCostLinCoord56; rw [hfbA4, hfbW4]
    cases ha4 : sb.a.a4
    · simp [lin4, ha4]
    · simp only [lin4, ha4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (4 : Fin 6).val = 4 from rfl, foldl_fin6_le4, foldl_fin6_le4, hfbA0, hfbA1, hfbA2, hfbA3, hfbA4, ha4]
      simp only [↓reduceIte, L, y, snWitnessL_diag, snWitnessY,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 4 0 = snToInt l40 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 4 1 = snToInt l41 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 4 2 = snToInt l42 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 4 3 = snToInt l43 from rfl]
      rw [pFloorDiv_cholSL56_mul, fCeilDiv_cholSL56_mul, snNatCeilShift56_eq,
          hmulN, haddN, Int.natCast_mul, Int.natCast_add, snToInt_bracketRes,
          snToInt_add, snToInt_add, snToInt_add, snToInt_add, snToInt_add, snToInt_add,
          snToInt_add, snToInt_add,
          (hp40 ha4).1, (hp40 ha4).2, (hp41 ha4).1, (hp41 ha4).2,
          (hp42 ha4).1, (hp42 ha4).2, (hp43 ha4).1, (hp43 ha4).2,
          (hg4 ha4).1, (hg4 ha4).2]
  have hlin5 : (Nat.cast lin5 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 5 := by
    unfold cholCostLinCoord56; rw [hfbA5, hfbW5]
    cases ha5 : sb.a.a5
    · simp [lin5, ha5]
    · simp only [lin5, ha5, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (5 : Fin 6).val = 5 from rfl, foldl_fin6_le5, foldl_fin6_le5, hfbA0, hfbA1, hfbA2, hfbA3, hfbA4, hfbA5, ha5]
      simp only [↓reduceIte, L, y, snWitnessL_diag, snWitnessY,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 5 0 = snToInt l50 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 5 1 = snToInt l51 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 5 2 = snToInt l52 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 5 3 = snToInt l53 from rfl,
        show snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 5 4 = snToInt l54 from rfl]
      rw [pFloorDiv_cholSL56_mul, fCeilDiv_cholSL56_mul, snNatCeilShift56_eq,
          hmulN, haddN, Int.natCast_mul, Int.natCast_add, snToInt_bracketRes,
          snToInt_add, snToInt_add, snToInt_add, snToInt_add, snToInt_add, snToInt_add,
          snToInt_add, snToInt_add, snToInt_add, snToInt_add,
          (hp50 ha5).1, (hp50 ha5).2, (hp51 ha5).1, (hp51 ha5).2,
          (hp52 ha5).1, (hp52 ha5).2, (hp53 ha5).1, (hp53 ha5).2,
          (hp54 ha5).1, (hp54 ha5).2, (hg5 ha5).1, (hg5 ha5).2]
  exact ⟨hlin0, hlin1, hlin2, hlin3, hlin4, hlin5⟩

private theorem sCholQuadraticCosts_eq (sb : SBox56) (fb : FlatBox56) (hm : SBoxMatchesFlat sb fb)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (g0 y1 y2 y3 y4 y5 : SN)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) :
    let D := snWitnessD d0 d1 d2 d3 d4 d5
    let y := snWitnessY g0 y1 y2 y3 y4 y5
    let q0 : Nat := Bool.casesOn sb.a.a0 Nat.zero (snNatCeilDiv (Nat.mul (snAbs g0) (snAbs g0)) (Nat.mul 2 d0))
    let q1 : Nat := Bool.casesOn sb.a.a1 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y1) (snAbs y1)) (Nat.mul 2 d1))
    let q2 : Nat := Bool.casesOn sb.a.a2 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y2) (snAbs y2)) (Nat.mul 2 d2))
    let q3 : Nat := Bool.casesOn sb.a.a3 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y3) (snAbs y3)) (Nat.mul 2 d3))
    let q4 : Nat := Bool.casesOn sb.a.a4 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y4) (snAbs y4)) (Nat.mul 2 d4))
    let q5 : Nat := Bool.casesOn sb.a.a5 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y5) (snAbs y5)) (Nat.mul 2 d5))
    (Nat.cast q0 : Int) = cholCostQCoord56 fb D y 0 ∧
    (Nat.cast q1 : Int) = cholCostQCoord56 fb D y 1 ∧
    (Nat.cast q2 : Int) = cholCostQCoord56 fb D y 2 ∧
    (Nat.cast q3 : Int) = cholCostQCoord56 fb D y 3 ∧
    (Nat.cast q4 : Int) = cholCostQCoord56 fb D y 4 ∧
    (Nat.cast q5 : Int) = cholCostQCoord56 fb D y 5 := by
  intro D y q0 q1 q2 q3 q4 q5
  have hfbA0 : fb.getA 0 = sb.a.a0 := hm.a0.symm
  have hfbA1 : fb.getA 1 = sb.a.a1 := hm.a1.symm
  have hfbA2 : fb.getA 2 = sb.a.a2 := hm.a2.symm
  have hfbA3 : fb.getA 3 = sb.a.a3 := hm.a3.symm
  have hfbA4 : fb.getA 4 = sb.a.a4 := hm.a4.symm
  have hfbA5 : fb.getA 5 = sb.a.a5 := hm.a5.symm
  have hq0 : (Nat.cast q0 : Int) = cholCostQCoord56 fb D y 0 := by
    unfold cholCostQCoord56; rw [hfbA0]
    cases ha0 : sb.a.a0
    · simp [q0, ha0]
    · simp only [q0, ha0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d0; omega), snAbs_sq_int]
      rw [show ((Nat.mul 2 d0 : Nat) : Int) = 2 * (d0 : Int) from Int.natCast_mul 2 d0]; rfl
  have hq1 : (Nat.cast q1 : Int) = cholCostQCoord56 fb D y 1 := by
    unfold cholCostQCoord56; rw [hfbA1]
    cases ha1 : sb.a.a1
    · simp [q1, ha1]
    · simp only [q1, ha1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d1; omega), snAbs_sq_int]
      rw [show ((Nat.mul 2 d1 : Nat) : Int) = 2 * (d1 : Int) from Int.natCast_mul 2 d1]; rfl
  have hq2 : (Nat.cast q2 : Int) = cholCostQCoord56 fb D y 2 := by
    unfold cholCostQCoord56; rw [hfbA2]
    cases ha2 : sb.a.a2
    · simp [q2, ha2]
    · simp only [q2, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d2; omega), snAbs_sq_int]
      rw [show ((Nat.mul 2 d2 : Nat) : Int) = 2 * (d2 : Int) from Int.natCast_mul 2 d2]; rfl
  have hq3 : (Nat.cast q3 : Int) = cholCostQCoord56 fb D y 3 := by
    unfold cholCostQCoord56; rw [hfbA3]
    cases ha3 : sb.a.a3
    · simp [q3, ha3]
    · simp only [q3, ha3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d3; omega), snAbs_sq_int]
      rw [show ((Nat.mul 2 d3 : Nat) : Int) = 2 * (d3 : Int) from Int.natCast_mul 2 d3]; rfl
  have hq4 : (Nat.cast q4 : Int) = cholCostQCoord56 fb D y 4 := by
    unfold cholCostQCoord56; rw [hfbA4]
    cases ha4 : sb.a.a4
    · simp [q4, ha4]
    · simp only [q4, ha4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d4; omega), snAbs_sq_int]
      rw [show ((Nat.mul 2 d4 : Nat) : Int) = 2 * (d4 : Int) from Int.natCast_mul 2 d4]; rfl
  have hq5 : (Nat.cast q5 : Int) = cholCostQCoord56 fb D y 5 := by
    unfold cholCostQCoord56; rw [hfbA5]
    cases ha5 : sb.a.a5
    · simp [q5, ha5]
    · simp only [q5, ha5, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [snNatCeilDiv_eq _ _ (by change 0 < 2 * d5; omega), snAbs_sq_int]
      rw [show ((Nat.mul 2 d5 : Nat) : Int) = 2 * (d5 : Int) from Int.natCast_mul 2 d5]; rfl
  exact ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩

private theorem sCholShiftCosts0To2_eq (sb : SBox56) (fb : FlatBox56) (hm : SBoxMatchesFlat sb fb) (root : SJet56)
    (lam1024 : Fin 6 → Nat)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (a00 a11 a22 : SN)
    (r10 r20 r21 r30 r31 r32 r40 r41 r42 r50 r51 r52 : Nat)
    (ha00 : sb.a.a0 = true → snToInt a00 = cholA_56 fb (sJetToFlatJet6 root) lam1024 0 0)
    (ha11 : sb.a.a1 = true → snToInt a11 = cholA_56 fb (sJetToFlatJet6 root) lam1024 1 1)
    (ha22 : sb.a.a2 = true → snToInt a22 = cholA_56 fb (sJetToFlatJet6 root) lam1024 2 2)
    (hr10_zero : sb.a.a1 = false ∨ sb.a.a0 = false → r10 = 0)
    (hr20_zero : sb.a.a2 = false ∨ sb.a.a0 = false → r20 = 0)
    (hr21_zero : sb.a.a2 = false ∨ sb.a.a1 = false → r21 = 0)
    (hr30_zero : sb.a.a3 = false ∨ sb.a.a0 = false → r30 = 0)
    (hr31_zero : sb.a.a3 = false ∨ sb.a.a1 = false → r31 = 0)
    (hr32_zero : sb.a.a3 = false ∨ sb.a.a2 = false → r32 = 0)
    (hr40_zero : sb.a.a4 = false ∨ sb.a.a0 = false → r40 = 0)
    (hr41_zero : sb.a.a4 = false ∨ sb.a.a1 = false → r41 = 0)
    (hr42_zero : sb.a.a4 = false ∨ sb.a.a2 = false → r42 = 0)
    (hr50_zero : sb.a.a5 = false ∨ sb.a.a0 = false → r50 = 0)
    (hr51_zero : sb.a.a5 = false ∨ sb.a.a1 = false → r51 = 0)
    (hr52_zero : sb.a.a5 = false ∨ sb.a.a2 = false → r52 = 0) :
    let L := snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
    let D := snWitnessD d0 d1 d2 d3 d4 d5
    let sqC (l : SN) (d : Nat) : Nat := snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d)
    let sh0 : Nat := Bool.casesOn sb.a.a0 Nat.zero
      (let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 sb.w.w1) sb.w.w0) (snNatCeilDiv (Nat.mul r20 sb.w.w2) sb.w.w0)) (snNatCeilDiv (Nat.mul r30 sb.w.w3) sb.w.w0)) (snNatCeilDiv (Nat.mul r40 sb.w.w4) sb.w.w0)) (snNatCeilDiv (Nat.mul r50 sb.w.w5) sb.w.w0)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 0) 70368744177664) (snSubPos (.pos (Nat.add d0 mOff)) a00)) sb.w.w0) sb.w.w0))
    let sh1 : Nat := Bool.casesOn sb.a.a1 Nat.zero
      (let mDiag := Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l10 d0)) d1
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 sb.w.w0) sb.w.w1) (snNatCeilDiv (Nat.mul r21 sb.w.w2) sb.w.w1)) (snNatCeilDiv (Nat.mul r31 sb.w.w3) sb.w.w1)) (snNatCeilDiv (Nat.mul r41 sb.w.w4) sb.w.w1)) (snNatCeilDiv (Nat.mul r51 sb.w.w5) sb.w.w1)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 1) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a11)) sb.w.w1) sb.w.w1))
    let sh2 : Nat := Bool.casesOn sb.a.a2 Nat.zero
      (let mDiag := Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l20 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l21 d1))) d2
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 sb.w.w0) sb.w.w2) (snNatCeilDiv (Nat.mul r21 sb.w.w1) sb.w.w2)) (snNatCeilDiv (Nat.mul r32 sb.w.w3) sb.w.w2)) (snNatCeilDiv (Nat.mul r42 sb.w.w4) sb.w.w2)) (snNatCeilDiv (Nat.mul r52 sb.w.w5) sb.w.w2)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 2) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a22)) sb.w.w2) sb.w.w2))
    (hr10_eq : sb.a.a1 = true → sb.a.a0 = true →
      (r10 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 1 0) →
    (hr20_eq : sb.a.a2 = true → sb.a.a0 = true →
      (r20 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 2 0) →
    (hr21_eq : sb.a.a2 = true → sb.a.a1 = true →
      (r21 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 2 1) →
    (hr30_eq : sb.a.a3 = true → sb.a.a0 = true →
      (r30 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 0) →
    (hr31_eq : sb.a.a3 = true → sb.a.a1 = true →
      (r31 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 1) →
    (hr32_eq : sb.a.a3 = true → sb.a.a2 = true →
      (r32 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 2) →
    (hr40_eq : sb.a.a4 = true → sb.a.a0 = true →
      (r40 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 0) →
    (hr41_eq : sb.a.a4 = true → sb.a.a1 = true →
      (r41 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 1) →
    (hr42_eq : sb.a.a4 = true → sb.a.a2 = true →
      (r42 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 2) →
    (hr50_eq : sb.a.a5 = true → sb.a.a0 = true →
      (r50 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 0) →
    (hr51_eq : sb.a.a5 = true → sb.a.a1 = true →
      (r51 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 1) →
    (hr52_eq : sb.a.a5 = true → sb.a.a2 = true →
      (r52 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 2) →
    (Nat.cast sh0 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 0 ∧
    (Nat.cast sh1 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 1 ∧
    (Nat.cast sh2 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 2 := by
  intro L D sqC sh0 sh1 sh2 hr10_eq hr20_eq hr21_eq hr30_eq hr31_eq hr32_eq hr40_eq hr41_eq hr42_eq hr50_eq hr51_eq hr52_eq
  have hfbA0 : fb.getA 0 = sb.a.a0 := hm.a0.symm
  have hfbA1 : fb.getA 1 = sb.a.a1 := hm.a1.symm
  have hfbA2 : fb.getA 2 = sb.a.a2 := hm.a2.symm
  have hfbA3 : fb.getA 3 = sb.a.a3 := hm.a3.symm
  have hfbA4 : fb.getA 4 = sb.a.a4 := hm.a4.symm
  have hfbA5 : fb.getA 5 = sb.a.a5 := hm.a5.symm
  have hfbW0 : fb.getW 0 = (sb.w.w0 : Int) := hm.w0.symm
  have hfbW1 : fb.getW 1 = (sb.w.w1 : Int) := hm.w1.symm
  have hfbW2 : fb.getW 2 = (sb.w.w2 : Int) := hm.w2.symm
  have hfbW3 : fb.getW 3 = (sb.w.w3 : Int) := hm.w3.symm
  have hfbW4 : fb.getW 4 = (sb.w.w4 : Int) := hm.w4.symm
  have hfbW5 : fb.getW 5 = (sb.w.w5 : Int) := hm.w5.symm
  have haddN : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmulN : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  have hpos : ∀ n : Nat, snToInt (.pos n) = (n : Int) := fun _ => rfl
  have hsh0 : (Nat.cast sh0 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 0 := by
    unfold cholCostShCoord56 cholDeficitCoord56; rw [hfbA0, hfbW0]
    cases ha0 : sb.a.a0
    · simp [sh0, ha0]
    · simp only [sh0, ha0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hw0 := hm.hw0 ha0
      rw [show (0 : Fin 6).val = 0 from rfl, foldl_fin6_le0, hfbA0, ha0]; simp only [↓reduceIte]
      have hdiag : (d0 : Int) = fCeilDiv (L 0 0 * L 0 0 * D 0) pS56 :=
        (fCeilDiv_cholSL56_sq_mul (d0 : Int)).symm
      have hoff : ((Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 sb.w.w1) sb.w.w0)
          (snNatCeilDiv (Nat.mul r20 sb.w.w2) sb.w.w0)) (snNatCeilDiv (Nat.mul r30 sb.w.w3) sb.w.w0))
          (snNatCeilDiv (Nat.mul r40 sb.w.w4) sb.w.w0)) (snNatCeilDiv (Nat.mul r50 sb.w.w5) sb.w.w0) : Nat) : Int) =
          (List.finRange 6).foldl (fun acc j => if j == (0 : Fin 6) || !fb.getA j then acc
            else acc + fCeilDiv (cholPairRes fb (sJetToFlatJet6 root) L D 0 j * fb.getW j) (sb.w.w0 : Int)) 0 := by
        rw [foldl_fin6_off0]; simp only [haddN, Int.natCast_add, hfbA1, hfbA2, hfbA3, hfbA4, hfbA5, hfbW1, hfbW2, hfbW3, hfbW4, hfbW5]
        rw [cholOff_term_eq sb.a.a1 r10 _ sb.w.w1 sb.w.w0 hw0 (fun h => hr10_zero (Or.inl h)) (fun h => by rw [hr10_eq h ha0, cholPairRes_symm]),
            cholOff_term_eq sb.a.a2 r20 _ sb.w.w2 sb.w.w0 hw0 (fun h => hr20_zero (Or.inl h)) (fun h => by rw [hr20_eq h ha0, cholPairRes_symm]),
            cholOff_term_eq sb.a.a3 r30 _ sb.w.w3 sb.w.w0 hw0 (fun h => hr30_zero (Or.inl h)) (fun h => by rw [hr30_eq h ha0, cholPairRes_symm]),
            cholOff_term_eq sb.a.a4 r40 _ sb.w.w4 sb.w.w0 hw0 (fun h => hr40_zero (Or.inl h)) (fun h => by rw [hr40_eq h ha0, cholPairRes_symm]),
            cholOff_term_eq sb.a.a5 r50 _ sb.w.w5 sb.w.w0 hw0 (fun h => hr50_zero (Or.inl h)) (fun h => by rw [hr50_eq h ha0, cholPairRes_symm])]
      rw [snNatCeilShift113_eq, hmulN, hmulN, Int.natCast_mul, Int.natCast_mul, haddN, Int.natCast_add,
          snToInt_subPos, hpos, haddN, Int.natCast_add, hdiag, hoff, ha00 ha0,
          hmulN, Int.natCast_mul]; rfl
  have hsh1 : (Nat.cast sh1 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 1 := by
    unfold cholCostShCoord56 cholDeficitCoord56; rw [hfbA1, hfbW1]
    cases ha1 : sb.a.a1
    · simp [sh1, ha1]
    · simp only [sh1, ha1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hw1 := hm.hw1 ha1
      rw [show (1 : Fin 6).val = 1 from rfl, foldl_fin6_le1, hfbA0, hfbA1, ha1]; simp only [↓reduceIte]
      have hdiag : ((Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l10 d0)) d1 : Nat) : Int) =
          (if sb.a.a0 = true then fCeilDiv (L 1 0 * L 1 0 * D 0) pS56 else 0) + fCeilDiv (L 1 1 * L 1 1 * D 1) pS56 := by
        rw [haddN, Int.natCast_add]; dsimp only [L, D, sqC]; rw [snWitnessL_diag, fCeilDiv_cholSL56_sq_mul, sqC_opt_eq]; rfl
      have hoff : ((Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 sb.w.w0) sb.w.w1)
          (snNatCeilDiv (Nat.mul r21 sb.w.w2) sb.w.w1)) (snNatCeilDiv (Nat.mul r31 sb.w.w3) sb.w.w1))
          (snNatCeilDiv (Nat.mul r41 sb.w.w4) sb.w.w1)) (snNatCeilDiv (Nat.mul r51 sb.w.w5) sb.w.w1) : Nat) : Int) =
          (List.finRange 6).foldl (fun acc j => if j == (1 : Fin 6) || !fb.getA j then acc
            else acc + fCeilDiv (cholPairRes fb (sJetToFlatJet6 root) L D 1 j * fb.getW j) (sb.w.w1 : Int)) 0 := by
        rw [foldl_fin6_off1]; simp only [haddN, Int.natCast_add, hfbA0, hfbA2, hfbA3, hfbA4, hfbA5, hfbW0, hfbW2, hfbW3, hfbW4, hfbW5]
        rw [cholOff_term_eq sb.a.a0 r10 _ sb.w.w0 sb.w.w1 hw1 (fun h => hr10_zero (Or.inr h)) (fun h => hr10_eq ha1 h),
            cholOff_term_eq sb.a.a2 r21 _ sb.w.w2 sb.w.w1 hw1 (fun h => hr21_zero (Or.inl h)) (fun h => by rw [hr21_eq h ha1, cholPairRes_symm]),
            cholOff_term_eq sb.a.a3 r31 _ sb.w.w3 sb.w.w1 hw1 (fun h => hr31_zero (Or.inl h)) (fun h => by rw [hr31_eq h ha1, cholPairRes_symm]),
            cholOff_term_eq sb.a.a4 r41 _ sb.w.w4 sb.w.w1 hw1 (fun h => hr41_zero (Or.inl h)) (fun h => by rw [hr41_eq h ha1, cholPairRes_symm]),
            cholOff_term_eq sb.a.a5 r51 _ sb.w.w5 sb.w.w1 hw1 (fun h => hr51_zero (Or.inl h)) (fun h => by rw [hr51_eq h ha1, cholPairRes_symm])]
      rw [snNatCeilShift113_eq, hmulN, hmulN, Int.natCast_mul, Int.natCast_mul, haddN, Int.natCast_add,
          snToInt_subPos, hpos, haddN, Int.natCast_add, hdiag, hoff, ha11 ha1,
          hmulN, Int.natCast_mul]; rfl
  have hsh2 : (Nat.cast sh2 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 2 := by
    unfold cholCostShCoord56 cholDeficitCoord56; rw [hfbA2, hfbW2]
    cases ha2 : sb.a.a2
    · simp [sh2, ha2]
    · simp only [sh2, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hw2 := hm.hw2 ha2
      rw [show (2 : Fin 6).val = 2 from rfl, foldl_fin6_le2, hfbA0, hfbA1, hfbA2, ha2]; simp only [↓reduceIte]
      have hdiag : ((Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l20 d0))
          (Bool.casesOn sb.a.a1 Nat.zero (sqC l21 d1))) d2 : Nat) : Int) =
          ((if sb.a.a0 = true then fCeilDiv (L 2 0 * L 2 0 * D 0) pS56 else 0) +
           (if sb.a.a1 = true then fCeilDiv (L 2 1 * L 2 1 * D 1) pS56 else 0)) + fCeilDiv (L 2 2 * L 2 2 * D 2) pS56 := by
        simp only [haddN, Int.natCast_add]; dsimp only [L, D, sqC]; rw [snWitnessL_diag, fCeilDiv_cholSL56_sq_mul, sqC_opt_eq, sqC_opt_eq]; rfl
      have hoff : ((Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 sb.w.w0) sb.w.w2)
          (snNatCeilDiv (Nat.mul r21 sb.w.w1) sb.w.w2)) (snNatCeilDiv (Nat.mul r32 sb.w.w3) sb.w.w2))
          (snNatCeilDiv (Nat.mul r42 sb.w.w4) sb.w.w2)) (snNatCeilDiv (Nat.mul r52 sb.w.w5) sb.w.w2) : Nat) : Int) =
          (List.finRange 6).foldl (fun acc j => if j == (2 : Fin 6) || !fb.getA j then acc
            else acc + fCeilDiv (cholPairRes fb (sJetToFlatJet6 root) L D 2 j * fb.getW j) (sb.w.w2 : Int)) 0 := by
        rw [foldl_fin6_off2]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA3, hfbA4, hfbA5, hfbW0, hfbW1, hfbW3, hfbW4, hfbW5]
        rw [cholOff_term_eq sb.a.a0 r20 _ sb.w.w0 sb.w.w2 hw2 (fun h => hr20_zero (Or.inr h)) (fun h => hr20_eq ha2 h),
            cholOff_term_eq sb.a.a1 r21 _ sb.w.w1 sb.w.w2 hw2 (fun h => hr21_zero (Or.inr h)) (fun h => hr21_eq ha2 h),
            cholOff_term_eq sb.a.a3 r32 _ sb.w.w3 sb.w.w2 hw2 (fun h => hr32_zero (Or.inl h)) (fun h => by rw [hr32_eq h ha2, cholPairRes_symm]),
            cholOff_term_eq sb.a.a4 r42 _ sb.w.w4 sb.w.w2 hw2 (fun h => hr42_zero (Or.inl h)) (fun h => by rw [hr42_eq h ha2, cholPairRes_symm]),
            cholOff_term_eq sb.a.a5 r52 _ sb.w.w5 sb.w.w2 hw2 (fun h => hr52_zero (Or.inl h)) (fun h => by rw [hr52_eq h ha2, cholPairRes_symm])]
      rw [snNatCeilShift113_eq, hmulN, hmulN, Int.natCast_mul, Int.natCast_mul, haddN, Int.natCast_add,
          snToInt_subPos, hpos, haddN, Int.natCast_add, hdiag, hoff, ha22 ha2,
          hmulN, Int.natCast_mul]; rfl
  exact ⟨hsh0, hsh1, hsh2⟩

private theorem sCholShiftCosts3To5_eq (sb : SBox56) (fb : FlatBox56) (hm : SBoxMatchesFlat sb fb) (root : SJet56)
    (lam1024 : Fin 6 → Nat)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (a33 a44 a55 : SN)
    (r30 r31 r32 r40 r41 r42 r43 r50 r51 r52 r53 r54 : Nat)
    (ha33 : sb.a.a3 = true → snToInt a33 = cholA_56 fb (sJetToFlatJet6 root) lam1024 3 3)
    (ha44 : sb.a.a4 = true → snToInt a44 = cholA_56 fb (sJetToFlatJet6 root) lam1024 4 4)
    (ha55 : sb.a.a5 = true → snToInt a55 = cholA_56 fb (sJetToFlatJet6 root) lam1024 5 5)
    (hr30_zero : sb.a.a3 = false ∨ sb.a.a0 = false → r30 = 0)
    (hr31_zero : sb.a.a3 = false ∨ sb.a.a1 = false → r31 = 0)
    (hr32_zero : sb.a.a3 = false ∨ sb.a.a2 = false → r32 = 0)
    (hr40_zero : sb.a.a4 = false ∨ sb.a.a0 = false → r40 = 0)
    (hr41_zero : sb.a.a4 = false ∨ sb.a.a1 = false → r41 = 0)
    (hr42_zero : sb.a.a4 = false ∨ sb.a.a2 = false → r42 = 0)
    (hr43_zero : sb.a.a4 = false ∨ sb.a.a3 = false → r43 = 0)
    (hr50_zero : sb.a.a5 = false ∨ sb.a.a0 = false → r50 = 0)
    (hr51_zero : sb.a.a5 = false ∨ sb.a.a1 = false → r51 = 0)
    (hr52_zero : sb.a.a5 = false ∨ sb.a.a2 = false → r52 = 0)
    (hr53_zero : sb.a.a5 = false ∨ sb.a.a3 = false → r53 = 0)
    (hr54_zero : sb.a.a5 = false ∨ sb.a.a4 = false → r54 = 0) :
    let L := snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
    let D := snWitnessD d0 d1 d2 d3 d4 d5
    let sqC (l : SN) (d : Nat) : Nat := snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d)
    let sh3 : Nat := Bool.casesOn sb.a.a3 Nat.zero
      (let mDiag := Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l30 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l31 d1))) (Bool.casesOn sb.a.a2 Nat.zero (sqC l32 d2))) d3
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 sb.w.w0) sb.w.w3) (snNatCeilDiv (Nat.mul r31 sb.w.w1) sb.w.w3)) (snNatCeilDiv (Nat.mul r32 sb.w.w2) sb.w.w3)) (snNatCeilDiv (Nat.mul r43 sb.w.w4) sb.w.w3)) (snNatCeilDiv (Nat.mul r53 sb.w.w5) sb.w.w3)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 3) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a33)) sb.w.w3) sb.w.w3))
    let sh4 : Nat := Bool.casesOn sb.a.a4 Nat.zero
      (let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l40 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l41 d1))) (Bool.casesOn sb.a.a2 Nat.zero (sqC l42 d2))) (Bool.casesOn sb.a.a3 Nat.zero (sqC l43 d3))) d4
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 sb.w.w0) sb.w.w4) (snNatCeilDiv (Nat.mul r41 sb.w.w1) sb.w.w4)) (snNatCeilDiv (Nat.mul r42 sb.w.w2) sb.w.w4)) (snNatCeilDiv (Nat.mul r43 sb.w.w3) sb.w.w4)) (snNatCeilDiv (Nat.mul r54 sb.w.w5) sb.w.w4)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 4) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a44)) sb.w.w4) sb.w.w4))
    let sh5 : Nat := Bool.casesOn sb.a.a5 Nat.zero
      (let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l50 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l51 d1))) (Bool.casesOn sb.a.a2 Nat.zero (sqC l52 d2))) (Bool.casesOn sb.a.a3 Nat.zero (sqC l53 d3))) (Bool.casesOn sb.a.a4 Nat.zero (sqC l54 d4))) d5
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 sb.w.w0) sb.w.w5) (snNatCeilDiv (Nat.mul r51 sb.w.w1) sb.w.w5)) (snNatCeilDiv (Nat.mul r52 sb.w.w2) sb.w.w5)) (snNatCeilDiv (Nat.mul r53 sb.w.w3) sb.w.w5)) (snNatCeilDiv (Nat.mul r54 sb.w.w4) sb.w.w5)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 5) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a55)) sb.w.w5) sb.w.w5))
    (hr30_eq : sb.a.a3 = true → sb.a.a0 = true →
      (r30 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 0) →
    (hr31_eq : sb.a.a3 = true → sb.a.a1 = true →
      (r31 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 1) →
    (hr32_eq : sb.a.a3 = true → sb.a.a2 = true →
      (r32 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 2) →
    (hr40_eq : sb.a.a4 = true → sb.a.a0 = true →
      (r40 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 0) →
    (hr41_eq : sb.a.a4 = true → sb.a.a1 = true →
      (r41 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 1) →
    (hr42_eq : sb.a.a4 = true → sb.a.a2 = true →
      (r42 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 2) →
    (hr43_eq : sb.a.a4 = true → sb.a.a3 = true →
      (r43 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 3) →
    (hr50_eq : sb.a.a5 = true → sb.a.a0 = true →
      (r50 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 0) →
    (hr51_eq : sb.a.a5 = true → sb.a.a1 = true →
      (r51 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 1) →
    (hr52_eq : sb.a.a5 = true → sb.a.a2 = true →
      (r52 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 2) →
    (hr53_eq : sb.a.a5 = true → sb.a.a3 = true →
      (r53 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 3) →
    (hr54_eq : sb.a.a5 = true → sb.a.a4 = true →
      (r54 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 4) →
    (Nat.cast sh3 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 3 ∧
    (Nat.cast sh4 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 4 ∧
    (Nat.cast sh5 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 5 := by
  intro L D sqC sh3 sh4 sh5 hr30_eq hr31_eq hr32_eq hr40_eq hr41_eq hr42_eq hr43_eq hr50_eq hr51_eq hr52_eq hr53_eq hr54_eq
  have hfbA0 : fb.getA 0 = sb.a.a0 := hm.a0.symm
  have hfbA1 : fb.getA 1 = sb.a.a1 := hm.a1.symm
  have hfbA2 : fb.getA 2 = sb.a.a2 := hm.a2.symm
  have hfbA3 : fb.getA 3 = sb.a.a3 := hm.a3.symm
  have hfbA4 : fb.getA 4 = sb.a.a4 := hm.a4.symm
  have hfbA5 : fb.getA 5 = sb.a.a5 := hm.a5.symm
  have hfbW0 : fb.getW 0 = (sb.w.w0 : Int) := hm.w0.symm
  have hfbW1 : fb.getW 1 = (sb.w.w1 : Int) := hm.w1.symm
  have hfbW2 : fb.getW 2 = (sb.w.w2 : Int) := hm.w2.symm
  have hfbW3 : fb.getW 3 = (sb.w.w3 : Int) := hm.w3.symm
  have hfbW4 : fb.getW 4 = (sb.w.w4 : Int) := hm.w4.symm
  have hfbW5 : fb.getW 5 = (sb.w.w5 : Int) := hm.w5.symm
  have haddN : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmulN : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  have hpos : ∀ n : Nat, snToInt (.pos n) = (n : Int) := fun _ => rfl
  have hsh3 : (Nat.cast sh3 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 3 := by
    unfold cholCostShCoord56 cholDeficitCoord56; rw [hfbA3, hfbW3]
    cases ha3 : sb.a.a3
    · simp [sh3, ha3]
    · simp only [sh3, ha3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hw3 := hm.hw3 ha3
      rw [show (3 : Fin 6).val = 3 from rfl, foldl_fin6_le3, hfbA0, hfbA1, hfbA2, hfbA3, ha3]; simp only [↓reduceIte]
      have hdiag : ((Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l30 d0))
          (Bool.casesOn sb.a.a1 Nat.zero (sqC l31 d1)))
          (Bool.casesOn sb.a.a2 Nat.zero (sqC l32 d2))) d3 : Nat) : Int) =
          (((if sb.a.a0 = true then fCeilDiv (L 3 0 * L 3 0 * D 0) pS56 else 0) +
            (if sb.a.a1 = true then fCeilDiv (L 3 1 * L 3 1 * D 1) pS56 else 0)) +
            (if sb.a.a2 = true then fCeilDiv (L 3 2 * L 3 2 * D 2) pS56 else 0)) + fCeilDiv (L 3 3 * L 3 3 * D 3) pS56 := by
        simp only [haddN, Int.natCast_add]; dsimp only [L, D, sqC]; rw [snWitnessL_diag, fCeilDiv_cholSL56_sq_mul, sqC_opt_eq, sqC_opt_eq, sqC_opt_eq]; rfl
      have hoff : ((Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 sb.w.w0) sb.w.w3)
          (snNatCeilDiv (Nat.mul r31 sb.w.w1) sb.w.w3)) (snNatCeilDiv (Nat.mul r32 sb.w.w2) sb.w.w3))
          (snNatCeilDiv (Nat.mul r43 sb.w.w4) sb.w.w3)) (snNatCeilDiv (Nat.mul r53 sb.w.w5) sb.w.w3) : Nat) : Int) =
          (List.finRange 6).foldl (fun acc j => if j == (3 : Fin 6) || !fb.getA j then acc
            else acc + fCeilDiv (cholPairRes fb (sJetToFlatJet6 root) L D 3 j * fb.getW j) (sb.w.w3 : Int)) 0 := by
        rw [foldl_fin6_off3]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA2, hfbA4, hfbA5, hfbW0, hfbW1, hfbW2, hfbW4, hfbW5]
        rw [cholOff_term_eq sb.a.a0 r30 _ sb.w.w0 sb.w.w3 hw3 (fun h => hr30_zero (Or.inr h)) (fun h => hr30_eq ha3 h),
            cholOff_term_eq sb.a.a1 r31 _ sb.w.w1 sb.w.w3 hw3 (fun h => hr31_zero (Or.inr h)) (fun h => hr31_eq ha3 h),
            cholOff_term_eq sb.a.a2 r32 _ sb.w.w2 sb.w.w3 hw3 (fun h => hr32_zero (Or.inr h)) (fun h => hr32_eq ha3 h),
            cholOff_term_eq sb.a.a4 r43 _ sb.w.w4 sb.w.w3 hw3 (fun h => hr43_zero (Or.inl h)) (fun h => by rw [hr43_eq h ha3, cholPairRes_symm]),
            cholOff_term_eq sb.a.a5 r53 _ sb.w.w5 sb.w.w3 hw3 (fun h => hr53_zero (Or.inl h)) (fun h => by rw [hr53_eq h ha3, cholPairRes_symm])]
      rw [snNatCeilShift113_eq, hmulN, hmulN, Int.natCast_mul, Int.natCast_mul, haddN, Int.natCast_add,
          snToInt_subPos, hpos, haddN, Int.natCast_add, hdiag, hoff, ha33 ha3,
          hmulN, Int.natCast_mul]; rfl
  have hsh4 : (Nat.cast sh4 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 4 := by
    unfold cholCostShCoord56 cholDeficitCoord56; rw [hfbA4, hfbW4]
    cases ha4 : sb.a.a4
    · simp [sh4, ha4]
    · simp only [sh4, ha4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hw4 := hm.hw4 ha4
      rw [show (4 : Fin 6).val = 4 from rfl, foldl_fin6_le4, hfbA0, hfbA1, hfbA2, hfbA3, hfbA4, ha4]; simp only [↓reduceIte]
      have hdiag : ((Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l40 d0))
          (Bool.casesOn sb.a.a1 Nat.zero (sqC l41 d1)))
          (Bool.casesOn sb.a.a2 Nat.zero (sqC l42 d2)))
          (Bool.casesOn sb.a.a3 Nat.zero (sqC l43 d3))) d4 : Nat) : Int) =
          ((((if sb.a.a0 = true then fCeilDiv (L 4 0 * L 4 0 * D 0) pS56 else 0) +
             (if sb.a.a1 = true then fCeilDiv (L 4 1 * L 4 1 * D 1) pS56 else 0)) +
             (if sb.a.a2 = true then fCeilDiv (L 4 2 * L 4 2 * D 2) pS56 else 0)) +
             (if sb.a.a3 = true then fCeilDiv (L 4 3 * L 4 3 * D 3) pS56 else 0)) + fCeilDiv (L 4 4 * L 4 4 * D 4) pS56 := by
        simp only [haddN, Int.natCast_add]; dsimp only [L, D, sqC]; rw [snWitnessL_diag, fCeilDiv_cholSL56_sq_mul, sqC_opt_eq, sqC_opt_eq, sqC_opt_eq, sqC_opt_eq]; rfl
      have hoff : ((Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 sb.w.w0) sb.w.w4)
          (snNatCeilDiv (Nat.mul r41 sb.w.w1) sb.w.w4)) (snNatCeilDiv (Nat.mul r42 sb.w.w2) sb.w.w4))
          (snNatCeilDiv (Nat.mul r43 sb.w.w3) sb.w.w4)) (snNatCeilDiv (Nat.mul r54 sb.w.w5) sb.w.w4) : Nat) : Int) =
          (List.finRange 6).foldl (fun acc j => if j == (4 : Fin 6) || !fb.getA j then acc
            else acc + fCeilDiv (cholPairRes fb (sJetToFlatJet6 root) L D 4 j * fb.getW j) (sb.w.w4 : Int)) 0 := by
        rw [foldl_fin6_off4]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA2, hfbA3, hfbA5, hfbW0, hfbW1, hfbW2, hfbW3, hfbW5]
        rw [cholOff_term_eq sb.a.a0 r40 _ sb.w.w0 sb.w.w4 hw4 (fun h => hr40_zero (Or.inr h)) (fun h => hr40_eq ha4 h),
            cholOff_term_eq sb.a.a1 r41 _ sb.w.w1 sb.w.w4 hw4 (fun h => hr41_zero (Or.inr h)) (fun h => hr41_eq ha4 h),
            cholOff_term_eq sb.a.a2 r42 _ sb.w.w2 sb.w.w4 hw4 (fun h => hr42_zero (Or.inr h)) (fun h => hr42_eq ha4 h),
            cholOff_term_eq sb.a.a3 r43 _ sb.w.w3 sb.w.w4 hw4 (fun h => hr43_zero (Or.inr h)) (fun h => hr43_eq ha4 h),
            cholOff_term_eq sb.a.a5 r54 _ sb.w.w5 sb.w.w4 hw4 (fun h => hr54_zero (Or.inl h)) (fun h => by rw [hr54_eq h ha4, cholPairRes_symm])]
      rw [snNatCeilShift113_eq, hmulN, hmulN, Int.natCast_mul, Int.natCast_mul, haddN, Int.natCast_add,
          snToInt_subPos, hpos, haddN, Int.natCast_add, hdiag, hoff, ha44 ha4,
          hmulN, Int.natCast_mul]; rfl
  have hsh5 : (Nat.cast sh5 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 5 := by
    unfold cholCostShCoord56 cholDeficitCoord56; rw [hfbA5, hfbW5]
    cases ha5 : sb.a.a5
    · simp [sh5, ha5]
    · simp only [sh5, ha5, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hw5 := hm.hw5 ha5
      rw [show (5 : Fin 6).val = 5 from rfl, foldl_fin6_le5, hfbA0, hfbA1, hfbA2, hfbA3, hfbA4, hfbA5, ha5]; simp only [↓reduceIte]
      have hdiag : ((Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l50 d0))
          (Bool.casesOn sb.a.a1 Nat.zero (sqC l51 d1)))
          (Bool.casesOn sb.a.a2 Nat.zero (sqC l52 d2)))
          (Bool.casesOn sb.a.a3 Nat.zero (sqC l53 d3)))
          (Bool.casesOn sb.a.a4 Nat.zero (sqC l54 d4))) d5 : Nat) : Int) =
          (((((if sb.a.a0 = true then fCeilDiv (L 5 0 * L 5 0 * D 0) pS56 else 0) +
              (if sb.a.a1 = true then fCeilDiv (L 5 1 * L 5 1 * D 1) pS56 else 0)) +
              (if sb.a.a2 = true then fCeilDiv (L 5 2 * L 5 2 * D 2) pS56 else 0)) +
              (if sb.a.a3 = true then fCeilDiv (L 5 3 * L 5 3 * D 3) pS56 else 0)) +
              (if sb.a.a4 = true then fCeilDiv (L 5 4 * L 5 4 * D 4) pS56 else 0)) + fCeilDiv (L 5 5 * L 5 5 * D 5) pS56 := by
        simp only [haddN, Int.natCast_add]; dsimp only [L, D, sqC]; rw [snWitnessL_diag, fCeilDiv_cholSL56_sq_mul, sqC_opt_eq, sqC_opt_eq, sqC_opt_eq, sqC_opt_eq, sqC_opt_eq]; rfl
      have hoff : ((Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 sb.w.w0) sb.w.w5)
          (snNatCeilDiv (Nat.mul r51 sb.w.w1) sb.w.w5)) (snNatCeilDiv (Nat.mul r52 sb.w.w2) sb.w.w5))
          (snNatCeilDiv (Nat.mul r53 sb.w.w3) sb.w.w5)) (snNatCeilDiv (Nat.mul r54 sb.w.w4) sb.w.w5) : Nat) : Int) =
          (List.finRange 6).foldl (fun acc j => if j == (5 : Fin 6) || !fb.getA j then acc
            else acc + fCeilDiv (cholPairRes fb (sJetToFlatJet6 root) L D 5 j * fb.getW j) (sb.w.w5 : Int)) 0 := by
        rw [foldl_fin6_off5]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA2, hfbA3, hfbA4, hfbW0, hfbW1, hfbW2, hfbW3, hfbW4]
        rw [cholOff_term_eq sb.a.a0 r50 _ sb.w.w0 sb.w.w5 hw5 (fun h => hr50_zero (Or.inr h)) (fun h => hr50_eq ha5 h),
            cholOff_term_eq sb.a.a1 r51 _ sb.w.w1 sb.w.w5 hw5 (fun h => hr51_zero (Or.inr h)) (fun h => hr51_eq ha5 h),
            cholOff_term_eq sb.a.a2 r52 _ sb.w.w2 sb.w.w5 hw5 (fun h => hr52_zero (Or.inr h)) (fun h => hr52_eq ha5 h),
            cholOff_term_eq sb.a.a3 r53 _ sb.w.w3 sb.w.w5 hw5 (fun h => hr53_zero (Or.inr h)) (fun h => hr53_eq ha5 h),
            cholOff_term_eq sb.a.a4 r54 _ sb.w.w4 sb.w.w5 hw5 (fun h => hr54_zero (Or.inr h)) (fun h => hr54_eq ha5 h)]
      rw [snNatCeilShift113_eq, hmulN, hmulN, Int.natCast_mul, Int.natCast_mul, haddN, Int.natCast_add,
          snToInt_subPos, hpos, haddN, Int.natCast_add, hdiag, hoff, ha55 ha5,
          hmulN, Int.natCast_mul]; rfl
  exact ⟨hsh3, hsh4, hsh5⟩

private theorem residual_zero (value : Nat) {a b : Bool}
    (h : a = false ∨ b = false) :
    Bool.casesOn a (0 : Nat) (Bool.casesOn b 0 value) = 0 := by
  rcases h with ha | hb
  · rw [ha]
  · rw [hb]
    cases a <;> rfl

private theorem sCholCheckCosts_imp
    (sb : SBox56) (fb : FlatBox56) (hm : SBoxMatchesFlat sb fb)
    (root : SJet56) (vLo : Nat) (hvlo : (sJetToFlatJet6 root).v.lo = (vLo : Int))
    (lam1024 : Fin 6 → Nat)
    (a00 a11 a22 a33 a44 a55 : SN)
    (a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54 : SN)
    (g0 g1 g2 g3 g4 g5 : SN)
    (rg0 rg1 rg2 rg3 rg4 rg5 : Nat)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
    (y1 y2 y3 y4 y5 : SN)
    (p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H
     p40L p40H p41L p41H p42L p42H p43L p43H
     p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H : SN)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hg0 : sb.a.a0 = true → snToInt g0 = cholG0_56 (sJetToFlatJet6 root) 0 ∧ (rg0 : Int) = cholRg_56 (sJetToFlatJet6 root) 0)
    (hg1 : sb.a.a1 = true → snToInt g1 = cholG0_56 (sJetToFlatJet6 root) 1 ∧ (rg1 : Int) = cholRg_56 (sJetToFlatJet6 root) 1)
    (hg2 : sb.a.a2 = true → snToInt g2 = cholG0_56 (sJetToFlatJet6 root) 2 ∧ (rg2 : Int) = cholRg_56 (sJetToFlatJet6 root) 2)
    (hg3 : sb.a.a3 = true → snToInt g3 = cholG0_56 (sJetToFlatJet6 root) 3 ∧ (rg3 : Int) = cholRg_56 (sJetToFlatJet6 root) 3)
    (hg4 : sb.a.a4 = true → snToInt g4 = cholG0_56 (sJetToFlatJet6 root) 4 ∧ (rg4 : Int) = cholRg_56 (sJetToFlatJet6 root) 4)
    (hg5 : sb.a.a5 = true → snToInt g5 = cholG0_56 (sJetToFlatJet6 root) 5 ∧ (rg5 : Int) = cholRg_56 (sJetToFlatJet6 root) 5)
    (ha00 : sb.a.a0 = true → snToInt a00 = cholA_56 fb (sJetToFlatJet6 root) lam1024 0 0)
    (ha11 : sb.a.a1 = true → snToInt a11 = cholA_56 fb (sJetToFlatJet6 root) lam1024 1 1)
    (ha22 : sb.a.a2 = true → snToInt a22 = cholA_56 fb (sJetToFlatJet6 root) lam1024 2 2)
    (ha33 : sb.a.a3 = true → snToInt a33 = cholA_56 fb (sJetToFlatJet6 root) lam1024 3 3)
    (ha44 : sb.a.a4 = true → snToInt a44 = cholA_56 fb (sJetToFlatJet6 root) lam1024 4 4)
    (ha55 : sb.a.a5 = true → snToInt a55 = cholA_56 fb (sJetToFlatJet6 root) lam1024 5 5)
    (ha10 : sb.a.a1 = true → sb.a.a0 = true → snToInt a10 = cholHMid_56 (sJetToFlatJet6 root) 1 0)
    (ha20 : sb.a.a2 = true → sb.a.a0 = true → snToInt a20 = cholHMid_56 (sJetToFlatJet6 root) 2 0)
    (ha21 : sb.a.a2 = true → sb.a.a1 = true → snToInt a21 = cholHMid_56 (sJetToFlatJet6 root) 2 1)
    (ha30 : sb.a.a3 = true → sb.a.a0 = true → snToInt a30 = cholHMid_56 (sJetToFlatJet6 root) 3 0)
    (ha31 : sb.a.a3 = true → sb.a.a1 = true → snToInt a31 = cholHMid_56 (sJetToFlatJet6 root) 3 1)
    (ha32 : sb.a.a3 = true → sb.a.a2 = true → snToInt a32 = cholHMid_56 (sJetToFlatJet6 root) 3 2)
    (ha40 : sb.a.a4 = true → sb.a.a0 = true → snToInt a40 = cholHMid_56 (sJetToFlatJet6 root) 4 0)
    (ha41 : sb.a.a4 = true → sb.a.a1 = true → snToInt a41 = cholHMid_56 (sJetToFlatJet6 root) 4 1)
    (ha42 : sb.a.a4 = true → sb.a.a2 = true → snToInt a42 = cholHMid_56 (sJetToFlatJet6 root) 4 2)
    (ha43 : sb.a.a4 = true → sb.a.a3 = true → snToInt a43 = cholHMid_56 (sJetToFlatJet6 root) 4 3)
    (ha50 : sb.a.a5 = true → sb.a.a0 = true → snToInt a50 = cholHMid_56 (sJetToFlatJet6 root) 5 0)
    (ha51 : sb.a.a5 = true → sb.a.a1 = true → snToInt a51 = cholHMid_56 (sJetToFlatJet6 root) 5 1)
    (ha52 : sb.a.a5 = true → sb.a.a2 = true → snToInt a52 = cholHMid_56 (sJetToFlatJet6 root) 5 2)
    (ha53 : sb.a.a5 = true → sb.a.a3 = true → snToInt a53 = cholHMid_56 (sJetToFlatJet6 root) 5 3)
    (ha54 : sb.a.a5 = true → sb.a.a4 = true → snToInt a54 = cholHMid_56 (sJetToFlatJet6 root) 5 4)
    (hp10 : sb.a.a1 = true → (snToInt p10L = if sb.a.a0 then pFloorDiv (snToInt l10 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p10H = if sb.a.a0 then fCeilDiv (snToInt l10 * snToInt g0) cholSL56 else 0))
    (hp20 : sb.a.a2 = true → (snToInt p20L = if sb.a.a0 then pFloorDiv (snToInt l20 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p20H = if sb.a.a0 then fCeilDiv (snToInt l20 * snToInt g0) cholSL56 else 0))
    (hp21 : sb.a.a2 = true → (snToInt p21L = if sb.a.a1 then pFloorDiv (snToInt l21 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p21H = if sb.a.a1 then fCeilDiv (snToInt l21 * snToInt y1) cholSL56 else 0))
    (hp30 : sb.a.a3 = true → (snToInt p30L = if sb.a.a0 then pFloorDiv (snToInt l30 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p30H = if sb.a.a0 then fCeilDiv (snToInt l30 * snToInt g0) cholSL56 else 0))
    (hp31 : sb.a.a3 = true → (snToInt p31L = if sb.a.a1 then pFloorDiv (snToInt l31 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p31H = if sb.a.a1 then fCeilDiv (snToInt l31 * snToInt y1) cholSL56 else 0))
    (hp32 : sb.a.a3 = true → (snToInt p32L = if sb.a.a2 then pFloorDiv (snToInt l32 * snToInt y2) cholSL56 else 0) ∧
                             (snToInt p32H = if sb.a.a2 then fCeilDiv (snToInt l32 * snToInt y2) cholSL56 else 0))
    (hp40 : sb.a.a4 = true → (snToInt p40L = if sb.a.a0 then pFloorDiv (snToInt l40 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p40H = if sb.a.a0 then fCeilDiv (snToInt l40 * snToInt g0) cholSL56 else 0))
    (hp41 : sb.a.a4 = true → (snToInt p41L = if sb.a.a1 then pFloorDiv (snToInt l41 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p41H = if sb.a.a1 then fCeilDiv (snToInt l41 * snToInt y1) cholSL56 else 0))
    (hp42 : sb.a.a4 = true → (snToInt p42L = if sb.a.a2 then pFloorDiv (snToInt l42 * snToInt y2) cholSL56 else 0) ∧
                             (snToInt p42H = if sb.a.a2 then fCeilDiv (snToInt l42 * snToInt y2) cholSL56 else 0))
    (hp43 : sb.a.a4 = true → (snToInt p43L = if sb.a.a3 then pFloorDiv (snToInt l43 * snToInt y3) cholSL56 else 0) ∧
                             (snToInt p43H = if sb.a.a3 then fCeilDiv (snToInt l43 * snToInt y3) cholSL56 else 0))
    (hp50 : sb.a.a5 = true → (snToInt p50L = if sb.a.a0 then pFloorDiv (snToInt l50 * snToInt g0) cholSL56 else 0) ∧
                             (snToInt p50H = if sb.a.a0 then fCeilDiv (snToInt l50 * snToInt g0) cholSL56 else 0))
    (hp51 : sb.a.a5 = true → (snToInt p51L = if sb.a.a1 then pFloorDiv (snToInt l51 * snToInt y1) cholSL56 else 0) ∧
                             (snToInt p51H = if sb.a.a1 then fCeilDiv (snToInt l51 * snToInt y1) cholSL56 else 0))
    (hp52 : sb.a.a5 = true → (snToInt p52L = if sb.a.a2 then pFloorDiv (snToInt l52 * snToInt y2) cholSL56 else 0) ∧
                             (snToInt p52H = if sb.a.a2 then fCeilDiv (snToInt l52 * snToInt y2) cholSL56 else 0))
    (hp53 : sb.a.a5 = true → (snToInt p53L = if sb.a.a3 then pFloorDiv (snToInt l53 * snToInt y3) cholSL56 else 0) ∧
                             (snToInt p53H = if sb.a.a3 then fCeilDiv (snToInt l53 * snToInt y3) cholSL56 else 0))
    (hp54 : sb.a.a5 = true → (snToInt p54L = if sb.a.a4 then pFloorDiv (snToInt l54 * snToInt y4) cholSL56 else 0) ∧
                             (snToInt p54H = if sb.a.a4 then fCeilDiv (snToInt l54 * snToInt y4) cholSL56 else 0))
    (hok : sCholCheckCosts vLo sb.a.a0 sb.a.a1 sb.a.a2 sb.a.a3 sb.a.a4 sb.a.a5
      sb.w.w0 sb.w.w1 sb.w.w2 sb.w.w3 sb.w.w4 sb.w.w5
      (Nat.mul (lam1024 0) 70368744177664) (Nat.mul (lam1024 1) 70368744177664)
      (Nat.mul (lam1024 2) 70368744177664) (Nat.mul (lam1024 3) 70368744177664)
      (Nat.mul (lam1024 4) 70368744177664) (Nat.mul (lam1024 5) 70368744177664)
      a00 a11 a22 a33 a44 a55
      a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54
      g0 g1 g2 g3 g4 g5 rg0 rg1 rg2 rg3 rg4 rg5
      d0 d1 d2 d3 d4 d5
      l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
      y1 y2 y3 y4 y5
      p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H
      p40L p40H p41L p41H p42L p42H p43L p43H
      p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H = true) :
    verifyDualCholWitness56 fb (sJetToFlatJet6 root) lam1024
      (snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54)
      (snWitnessD d0 d1 d2 d3 d4 d5) (snWitnessY g0 y1 y2 y3 y4 y5) = true := by
  let L := snWitnessL l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
  let D := snWitnessD d0 d1 d2 d3 d4 d5
  let y := snWitnessY g0 y1 y2 y3 y4 y5
  have hfbA0 : fb.getA 0 = sb.a.a0 := hm.a0.symm
  have hfbA1 : fb.getA 1 = sb.a.a1 := hm.a1.symm
  have hfbA2 : fb.getA 2 = sb.a.a2 := hm.a2.symm
  have hfbA3 : fb.getA 3 = sb.a.a3 := hm.a3.symm
  have hfbA4 : fb.getA 4 = sb.a.a4 := hm.a4.symm
  have hfbA5 : fb.getA 5 = sb.a.a5 := hm.a5.symm
  unfold sCholCheckCosts at hok
  dsimp only at hok
  -- Extract the final `Nat.ble` from `hok`
  let lin0 : Nat := Bool.casesOn sb.a.a0 Nat.zero (snNatCeilShift56 (Nat.mul rg0 sb.w.w0))
  let lin1 : Nat := Bool.casesOn sb.a.a1 Nat.zero
    (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g1 (snAdd p10L y1) (snAdd p10H y1)) rg1) sb.w.w1))
  let lin2 : Nat := Bool.casesOn sb.a.a2 Nat.zero
    (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g2 (snAdd (snAdd p20L p21L) y2) (snAdd (snAdd p20H p21H) y2)) rg2) sb.w.w2))
  let lin3 : Nat := Bool.casesOn sb.a.a3 Nat.zero
    (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g3 (snAdd (snAdd (snAdd p30L p31L) p32L) y3) (snAdd (snAdd (snAdd p30H p31H) p32H) y3)) rg3) sb.w.w3))
  let lin4 : Nat := Bool.casesOn sb.a.a4 Nat.zero
    (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g4 (snAdd (snAdd (snAdd (snAdd p40L p41L) p42L) p43L) y4) (snAdd (snAdd (snAdd (snAdd p40H p41H) p42H) p43H) y4)) rg4) sb.w.w4))
  let lin5 : Nat := Bool.casesOn sb.a.a5 Nat.zero
    (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd p50L p51L) p52L) p53L) p54L) y5) (snAdd (snAdd (snAdd (snAdd (snAdd p50H p51H) p52H) p53H) p54H) y5)) rg5) sb.w.w5))
  let q0 : Nat := Bool.casesOn sb.a.a0 Nat.zero (snNatCeilDiv (Nat.mul (snAbs g0) (snAbs g0)) (Nat.mul 2 d0))
  let q1 : Nat := Bool.casesOn sb.a.a1 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y1) (snAbs y1)) (Nat.mul 2 d1))
  let q2 : Nat := Bool.casesOn sb.a.a2 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y2) (snAbs y2)) (Nat.mul 2 d2))
  let q3 : Nat := Bool.casesOn sb.a.a3 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y3) (snAbs y3)) (Nat.mul 2 d3))
  let q4 : Nat := Bool.casesOn sb.a.a4 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y4) (snAbs y4)) (Nat.mul 2 d4))
  let q5 : Nat := Bool.casesOn sb.a.a5 Nat.zero (snNatCeilDiv (Nat.mul (snAbs y5) (snAbs y5)) (Nat.mul 2 d5))
  let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) (Nat.add lin2 lin3)) (Nat.add lin4 lin5)
  let totQ := Nat.add (Nat.add (Nat.add q0 q1) (Nat.add q2 q3)) (Nat.add q4 q5)
  cases hpre : Nat.ble vLo (Nat.add totLin totQ) with
  | true =>
    change Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ)) _ false = true at hok
    rw [hpre] at hok; cases hok
  | false =>
    change Bool.casesOn (Nat.ble vLo (Nat.add totLin totQ)) _ false = true at hok
    rw [hpre] at hok; dsimp only at hok
    let fcT (a b : SN) (d : Nat) : SN × SN := snFloorCeil56 (snMulNat (snMul a b) d)
    let fcL (a : SN) (d : Nat) : SN × SN := snFloorCeil28 (snMulNat a d)
    let sqC (l : SN) (d : Nat) : Nat := snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d)
    let r10 : Nat := Bool.casesOn sb.a.a1 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (let p := fcL l10 d0; snBracketRes a10 p.1 p.2))
    let r20 : Nat := Bool.casesOn sb.a.a2 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (let p := fcL l20 d0; snBracketRes a20 p.1 p.2))
    let r21 : Nat := Bool.casesOn sb.a.a2 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l20 l10 d0); let p1 := fcL l21 d1; snBracketRes a21 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
    let r30 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (let p := fcL l30 d0; snBracketRes a30 p.1 p.2))
    let r31 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l30 l10 d0); let p1 := fcL l31 d1; snBracketRes a31 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
    let r32 : Nat := Bool.casesOn sb.a.a3 Nat.zero (Bool.casesOn sb.a.a2 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l30 l20 d0); let p1 : SN × SN := Bool.casesOn sb.a.a1 (snZero, snZero) (fcT l31 l21 d1); let p2 := fcL l32 d2; snBracketRes a32 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
    let r40 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (let p := fcL l40 d0; snBracketRes a40 p.1 p.2))
    let r41 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l40 l10 d0); let p1 := fcL l41 d1; snBracketRes a41 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
    let r42 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a2 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l40 l20 d0); let p1 : SN × SN := Bool.casesOn sb.a.a1 (snZero, snZero) (fcT l41 l21 d1); let p2 := fcL l42 d2; snBracketRes a42 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
    let r43 : Nat := Bool.casesOn sb.a.a4 Nat.zero (Bool.casesOn sb.a.a3 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l40 l30 d0); let p1 : SN × SN := Bool.casesOn sb.a.a1 (snZero, snZero) (fcT l41 l31 d1); let p2 : SN × SN := Bool.casesOn sb.a.a2 (snZero, snZero) (fcT l42 l32 d2); let p3 := fcL l43 d3; snBracketRes a43 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2)))
    let r50 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a0 Nat.zero (let p := fcL l50 d0; snBracketRes a50 p.1 p.2))
    let r51 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a1 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l50 l10 d0); let p1 := fcL l51 d1; snBracketRes a51 (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)))
    let r52 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a2 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l50 l20 d0); let p1 : SN × SN := Bool.casesOn sb.a.a1 (snZero, snZero) (fcT l51 l21 d1); let p2 := fcL l52 d2; snBracketRes a52 (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)))
    let r53 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a3 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l50 l30 d0); let p1 : SN × SN := Bool.casesOn sb.a.a1 (snZero, snZero) (fcT l51 l31 d1); let p2 : SN × SN := Bool.casesOn sb.a.a2 (snZero, snZero) (fcT l52 l32 d2); let p3 := fcL l53 d3; snBracketRes a53 (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2)))
    let r54 : Nat := Bool.casesOn sb.a.a5 Nat.zero (Bool.casesOn sb.a.a4 Nat.zero (let p0 : SN × SN := Bool.casesOn sb.a.a0 (snZero, snZero) (fcT l50 l40 d0); let p1 : SN × SN := Bool.casesOn sb.a.a1 (snZero, snZero) (fcT l51 l41 d1); let p2 : SN × SN := Bool.casesOn sb.a.a2 (snZero, snZero) (fcT l52 l42 d2); let p3 : SN × SN := Bool.casesOn sb.a.a3 (snZero, snZero) (fcT l53 l43 d3); let p4 := fcL l54 d4; snBracketRes a54 (snAdd (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) p4.1) (snAdd (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2) p4.2)))
    let sh0 : Nat := Bool.casesOn sb.a.a0 Nat.zero
      (let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 sb.w.w1) sb.w.w0) (snNatCeilDiv (Nat.mul r20 sb.w.w2) sb.w.w0)) (snNatCeilDiv (Nat.mul r30 sb.w.w3) sb.w.w0)) (snNatCeilDiv (Nat.mul r40 sb.w.w4) sb.w.w0)) (snNatCeilDiv (Nat.mul r50 sb.w.w5) sb.w.w0)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 0) 70368744177664) (snSubPos (.pos (Nat.add d0 mOff)) a00)) sb.w.w0) sb.w.w0))
    let sh1 : Nat := Bool.casesOn sb.a.a1 Nat.zero
      (let mDiag := Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l10 d0)) d1
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 sb.w.w0) sb.w.w1) (snNatCeilDiv (Nat.mul r21 sb.w.w2) sb.w.w1)) (snNatCeilDiv (Nat.mul r31 sb.w.w3) sb.w.w1)) (snNatCeilDiv (Nat.mul r41 sb.w.w4) sb.w.w1)) (snNatCeilDiv (Nat.mul r51 sb.w.w5) sb.w.w1)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 1) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a11)) sb.w.w1) sb.w.w1))
    let sh2 : Nat := Bool.casesOn sb.a.a2 Nat.zero
      (let mDiag := Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l20 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l21 d1))) d2
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 sb.w.w0) sb.w.w2) (snNatCeilDiv (Nat.mul r21 sb.w.w1) sb.w.w2)) (snNatCeilDiv (Nat.mul r32 sb.w.w3) sb.w.w2)) (snNatCeilDiv (Nat.mul r42 sb.w.w4) sb.w.w2)) (snNatCeilDiv (Nat.mul r52 sb.w.w5) sb.w.w2)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 2) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a22)) sb.w.w2) sb.w.w2))
    let sh3 : Nat := Bool.casesOn sb.a.a3 Nat.zero
      (let mDiag := Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l30 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l31 d1))) (Bool.casesOn sb.a.a2 Nat.zero (sqC l32 d2))) d3
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 sb.w.w0) sb.w.w3) (snNatCeilDiv (Nat.mul r31 sb.w.w1) sb.w.w3)) (snNatCeilDiv (Nat.mul r32 sb.w.w2) sb.w.w3)) (snNatCeilDiv (Nat.mul r43 sb.w.w4) sb.w.w3)) (snNatCeilDiv (Nat.mul r53 sb.w.w5) sb.w.w3)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 3) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a33)) sb.w.w3) sb.w.w3))
    let sh4 : Nat := Bool.casesOn sb.a.a4 Nat.zero
      (let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l40 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l41 d1))) (Bool.casesOn sb.a.a2 Nat.zero (sqC l42 d2))) (Bool.casesOn sb.a.a3 Nat.zero (sqC l43 d3))) d4
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 sb.w.w0) sb.w.w4) (snNatCeilDiv (Nat.mul r41 sb.w.w1) sb.w.w4)) (snNatCeilDiv (Nat.mul r42 sb.w.w2) sb.w.w4)) (snNatCeilDiv (Nat.mul r43 sb.w.w3) sb.w.w4)) (snNatCeilDiv (Nat.mul r54 sb.w.w5) sb.w.w4)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 4) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a44)) sb.w.w4) sb.w.w4))
    let sh5 : Nat := Bool.casesOn sb.a.a5 Nat.zero
      (let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Bool.casesOn sb.a.a0 Nat.zero (sqC l50 d0)) (Bool.casesOn sb.a.a1 Nat.zero (sqC l51 d1))) (Bool.casesOn sb.a.a2 Nat.zero (sqC l52 d2))) (Bool.casesOn sb.a.a3 Nat.zero (sqC l53 d3))) (Bool.casesOn sb.a.a4 Nat.zero (sqC l54 d4))) d5
       let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 sb.w.w0) sb.w.w5) (snNatCeilDiv (Nat.mul r51 sb.w.w1) sb.w.w5)) (snNatCeilDiv (Nat.mul r52 sb.w.w2) sb.w.w5)) (snNatCeilDiv (Nat.mul r53 sb.w.w3) sb.w.w5)) (snNatCeilDiv (Nat.mul r54 sb.w.w4) sb.w.w5)
       snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (Nat.mul (lam1024 5) 70368744177664) (snSubPos (.pos (Nat.add mDiag mOff)) a55)) sb.w.w5) sb.w.w5))
    let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) (Nat.add sh2 sh3)) (Nat.add sh4 sh5)
    have hble : Nat.add (Nat.add (Nat.add totLin totSh) totQ) 1 ≤ vLo := nat_ble_true hok
    -- 1. Linear cost equalities
    obtain ⟨hlin0, hlin1, hlin2, hlin3, hlin4, hlin5⟩ := sCholLinearCosts_eq sb fb hm root
      l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 g0 g1 g2 g3 g4 g5 y1 y2 y3 y4 y5 rg0 rg1 rg2 rg3 rg4 rg5
      p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H p40L p40H p41L p41H p42L p42H p43L p43H p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H
      hg0 hg1 hg2 hg3 hg4 hg5 hp10 hp20 hp21 hp30 hp31 hp32 hp40 hp41 hp42 hp43 hp50 hp51 hp52 hp53 hp54
    -- 2. Quadratic cost equalities
    obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩ :=
      sCholQuadraticCosts_eq sb fb hm d0 d1 d2 d3 d4 d5 g0 y1 y2 y3 y4 y5 hd0 hd1 hd2 hd3 hd4 hd5
    -- 3. Off-diagonal residual equalities (15 pairs, symmetric via cholPairRes_symm)
    have hr10_eq : sb.a.a1 = true → sb.a.a0 = true → (Nat.cast r10 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 1 0 := by
      intro h1 h0; simp only [r10, h1, h0, fcL]
      exact cholRes_j0 fb (sJetToFlatJet6 root) L D 1 (by rw [hfbA1, h1]) (by rw [hfbA0, h0]) a10 l10 d0 (ha10 h1 h0) rfl rfl rfl
    have hr20_eq : sb.a.a2 = true → sb.a.a0 = true → (Nat.cast r20 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 2 0 := by
      intro h2 h0; simp only [r20, h2, h0, fcL]
      exact cholRes_j0 fb (sJetToFlatJet6 root) L D 2 (by rw [hfbA2, h2]) (by rw [hfbA0, h0]) a20 l20 d0 (ha20 h2 h0) rfl rfl rfl
    have hr21_eq : sb.a.a2 = true → sb.a.a1 = true → (Nat.cast r21 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 2 1 := by
      intro h2 h1; simp only [r21, h2, h1, fcT, fcL, ← hfbA0]
      exact cholRes_j1 fb (sJetToFlatJet6 root) L D 2 (by decide) (by rw [hfbA2, h2]) (by rw [hfbA1, h1]) a21 l20 l10 l21 d0 d1 (ha21 h2 h1) rfl rfl rfl rfl rfl rfl
    have hr30_eq : sb.a.a3 = true → sb.a.a0 = true → (Nat.cast r30 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 0 := by
      intro h3 h0; simp only [r30, h3, h0, fcL]
      exact cholRes_j0 fb (sJetToFlatJet6 root) L D 3 (by rw [hfbA3, h3]) (by rw [hfbA0, h0]) a30 l30 d0 (ha30 h3 h0) rfl rfl rfl
    have hr31_eq : sb.a.a3 = true → sb.a.a1 = true → (Nat.cast r31 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 1 := by
      intro h3 h1; simp only [r31, h3, h1, fcT, fcL, ← hfbA0]
      exact cholRes_j1 fb (sJetToFlatJet6 root) L D 3 (by decide) (by rw [hfbA3, h3]) (by rw [hfbA1, h1]) a31 l30 l10 l31 d0 d1 (ha31 h3 h1) rfl rfl rfl rfl rfl rfl
    have hr32_eq : sb.a.a3 = true → sb.a.a2 = true → (Nat.cast r32 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 3 2 := by
      intro h3 h2; simp only [r32, h3, h2, fcT, fcL, ← hfbA0, ← hfbA1]
      exact cholRes_j2 fb (sJetToFlatJet6 root) L D 3 (by decide) (by rw [hfbA3, h3]) (by rw [hfbA2, h2]) a32 l30 l20 l31 l21 l32 d0 d1 d2 (ha32 h3 h2) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hr40_eq : sb.a.a4 = true → sb.a.a0 = true → (Nat.cast r40 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 0 := by
      intro h4 h0; simp only [r40, h4, h0, fcL]
      exact cholRes_j0 fb (sJetToFlatJet6 root) L D 4 (by rw [hfbA4, h4]) (by rw [hfbA0, h0]) a40 l40 d0 (ha40 h4 h0) rfl rfl rfl
    have hr41_eq : sb.a.a4 = true → sb.a.a1 = true → (Nat.cast r41 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 1 := by
      intro h4 h1; simp only [r41, h4, h1, fcT, fcL, ← hfbA0]
      exact cholRes_j1 fb (sJetToFlatJet6 root) L D 4 (by decide) (by rw [hfbA4, h4]) (by rw [hfbA1, h1]) a41 l40 l10 l41 d0 d1 (ha41 h4 h1) rfl rfl rfl rfl rfl rfl
    have hr42_eq : sb.a.a4 = true → sb.a.a2 = true → (Nat.cast r42 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 2 := by
      intro h4 h2; simp only [r42, h4, h2, fcT, fcL, ← hfbA0, ← hfbA1]
      exact cholRes_j2 fb (sJetToFlatJet6 root) L D 4 (by decide) (by rw [hfbA4, h4]) (by rw [hfbA2, h2]) a42 l40 l20 l41 l21 l42 d0 d1 d2 (ha42 h4 h2) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hr43_eq : sb.a.a4 = true → sb.a.a3 = true → (Nat.cast r43 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 4 3 := by
      intro h4 h3; simp only [r43, h4, h3, fcT, fcL, ← hfbA0, ← hfbA1, ← hfbA2]
      exact cholRes_j3 fb (sJetToFlatJet6 root) L D 4 (by decide) (by rw [hfbA4, h4]) (by rw [hfbA3, h3]) a43 l40 l30 l41 l31 l42 l32 l43 d0 d1 d2 d3 (ha43 h4 h3) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hr50_eq : sb.a.a5 = true → sb.a.a0 = true → (Nat.cast r50 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 0 := by
      intro h5 h0; simp only [r50, h5, h0, fcL]
      exact cholRes_j0 fb (sJetToFlatJet6 root) L D 5 (by rw [hfbA5, h5]) (by rw [hfbA0, h0]) a50 l50 d0 (ha50 h5 h0) rfl rfl rfl
    have hr51_eq : sb.a.a5 = true → sb.a.a1 = true → (Nat.cast r51 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 1 := by
      intro h5 h1; simp only [r51, h5, h1, fcT, fcL, ← hfbA0]
      exact cholRes_j1 fb (sJetToFlatJet6 root) L D 5 (by decide) (by rw [hfbA5, h5]) (by rw [hfbA1, h1]) a51 l50 l10 l51 d0 d1 (ha51 h5 h1) rfl rfl rfl rfl rfl rfl
    have hr52_eq : sb.a.a5 = true → sb.a.a2 = true → (Nat.cast r52 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 2 := by
      intro h5 h2; simp only [r52, h5, h2, fcT, fcL, ← hfbA0, ← hfbA1]
      exact cholRes_j2 fb (sJetToFlatJet6 root) L D 5 (by decide) (by rw [hfbA5, h5]) (by rw [hfbA2, h2]) a52 l50 l20 l51 l21 l52 d0 d1 d2 (ha52 h5 h2) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hr53_eq : sb.a.a5 = true → sb.a.a3 = true → (Nat.cast r53 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 3 := by
      intro h5 h3; simp only [r53, h5, h3, fcT, fcL, ← hfbA0, ← hfbA1, ← hfbA2]
      exact cholRes_j3 fb (sJetToFlatJet6 root) L D 5 (by decide) (by rw [hfbA5, h5]) (by rw [hfbA3, h3]) a53 l50 l30 l51 l31 l52 l32 l53 d0 d1 d2 d3 (ha53 h5 h3) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hr54_eq : sb.a.a5 = true → sb.a.a4 = true → (Nat.cast r54 : Int) = cholPairRes fb (sJetToFlatJet6 root) L D 5 4 := by
      intro h5 h4; simp only [r54, h5, h4, fcT, fcL, ← hfbA0, ← hfbA1, ← hfbA2, ← hfbA3]
      exact cholRes_j4 fb (sJetToFlatJet6 root) L D (by rw [hfbA5, h5]) (by rw [hfbA4, h4]) a54 l50 l40 l51 l41 l52 l42 l53 l43 l54 d0 d1 d2 d3 d4 (ha54 h5 h4) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    -- 4. Shift cost equalities
    obtain ⟨hsh0, hsh1, hsh2⟩ :=
      sCholShiftCosts0To2_eq sb fb hm root lam1024
        l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 d0 d1 d2 d3 d4 d5 a00 a11 a22
        r10 r20 r21 r30 r31 r32 r40 r41 r42 r50 r51 r52 ha00 ha11 ha22
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        hr10_eq hr20_eq hr21_eq hr30_eq hr31_eq hr32_eq hr40_eq hr41_eq hr42_eq hr50_eq hr51_eq hr52_eq
    obtain ⟨hsh3, hsh4, hsh5⟩ :=
      sCholShiftCosts3To5_eq sb fb hm root lam1024
        l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 d0 d1 d2 d3 d4 d5 a33 a44 a55
        r30 r31 r32 r40 r41 r42 r43 r50 r51 r52 r53 r54 ha33 ha44 ha55
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        (residual_zero _)
        hr30_eq hr31_eq hr32_eq hr40_eq hr41_eq hr42_eq hr43_eq hr50_eq hr51_eq hr52_eq hr53_eq hr54_eq
    -- 5. Combine into `verifyDualCholWitness56`
    unfold verifyDualCholWitness56
    have hdPos : (List.finRange 6).all (fun k => !fb.getA k || decide (0 < D k)) = true :=
      all_fin6_dPos fb.getA D (by change (0 : Int) < (d0 : Int); omega)
        (by change (0 : Int) < (d1 : Int); omega) (by change (0 : Int) < (d2 : Int); omega)
        (by change (0 : Int) < (d3 : Int); omega) (by change (0 : Int) < (d4 : Int); omega)
        (by change (0 : Int) < (d5 : Int); omega)
    rw [hdPos]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_fin6, foldl_fin6, foldl_fin6, hvlo, decide_eq_true_iff]
    change (Nat.cast lin0 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 0 at hlin0
    change (Nat.cast lin1 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 1 at hlin1
    change (Nat.cast lin2 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 2 at hlin2
    change (Nat.cast lin3 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 3 at hlin3
    change (Nat.cast lin4 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 4 at hlin4
    change (Nat.cast lin5 : Int) = cholCostLinCoord56 fb (sJetToFlatJet6 root) L y 5 at hlin5
    change (Nat.cast sh0 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 0 at hsh0
    change (Nat.cast sh1 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 1 at hsh1
    change (Nat.cast sh2 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 2 at hsh2
    change (Nat.cast sh3 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 3 at hsh3
    change (Nat.cast sh4 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 4 at hsh4
    change (Nat.cast sh5 : Int) = cholCostShCoord56 fb (sJetToFlatJet6 root) lam1024 L D 5 at hsh5
    change (Nat.cast q0 : Int) = cholCostQCoord56 fb D y 0 at hq0
    change (Nat.cast q1 : Int) = cholCostQCoord56 fb D y 1 at hq1
    change (Nat.cast q2 : Int) = cholCostQCoord56 fb D y 2 at hq2
    change (Nat.cast q3 : Int) = cholCostQCoord56 fb D y 3 at hq3
    change (Nat.cast q4 : Int) = cholCostQCoord56 fb D y 4 at hq4
    change (Nat.cast q5 : Int) = cholCostQCoord56 fb D y 5 at hq5
    rw [← hlin0, ← hlin1, ← hlin2, ← hlin3, ← hlin4, ← hlin5,
        ← hsh0, ← hsh1, ← hsh2, ← hsh3, ← hsh4, ← hsh5,
        ← hq0, ← hq1, ← hq2, ← hq3, ← hq4, ← hq5]
    change (((lin0 + lin1 + (lin2 + lin3) + (lin4 + lin5)) +
      (sh0 + sh1 + (sh2 + sh3) + (sh4 + sh5)) +
      (q0 + q1 + (q2 + q3) + (q4 + q5)) + 1 : Nat)) ≤ vLo at hble
    omega

private theorem p_pair_eq (actj : Bool) (l y : SN) :
    let q : SN × SN := Bool.casesOn actj (snZero, snZero) (snFloorCeil28 (snMul l y))
    (snToInt q.1 = if actj then pFloorDiv (snToInt l * snToInt y) cholSL56 else 0) ∧
    (snToInt q.2 = if actj then fCeilDiv (snToInt l * snToInt y) cholSL56 else 0) := by
  cases actj with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have h := snFloorCeil28_eq (snMul l y)
    rw [snToInt_mul] at h
    exact h

private theorem chol_midRadius_from_projection {root : SJet56} {i j : Fin 6} {I : SI}
    (hproj : (sJetToFlatJet6 root).getE i j = siToFQI I)
    (hbound : ((sJetToFlatJet6 root).getE i j).lo ≤ ((sJetToFlatJet6 root).getE i j).hi) :
    snToInt (siMidRad I).1 = cholHMid_56 (sJetToFlatJet6 root) i j ∧
      ((siMidRad I).2 : Int) = cholHRad_56 (sJetToFlatJet6 root) i j := by
  have hvalid := siValid_of_fqi_le (by rwa [← hproj])
  unfold cholHMid_56 cholHRad_56
  rw [hproj]
  exact siMidRad_eq I hvalid

private theorem positiveActiveDiagonal {active : Bool} {value : SN} {d : Nat}
    (h : Bool.casesOn active (some 1) (snToPosNat? value) = some d) : 0 < d := by
  cases active
  · cases h
    exact Nat.zero_lt_one
  · exact snToPosNat?_some h

private theorem sCheckDualChol56_imp_aux (sb : SBox56) (fb : FlatBox56)
    (hm : SBoxMatchesFlat sb fb) (root : SJet56) (lam1024 : Fin 6 → Nat)
    (hG : ∀ i : Fin 6, fb.getA i = true →
      ((sJetToFlatJet6 root).getG i).lo ≤ ((sJetToFlatJet6 root).getG i).hi)
    (hE : ∀ i j : Fin 6, fb.getA i = true → fb.getA j = true →
      ((sJetToFlatJet6 root).getE i j).lo ≤ ((sJetToFlatJet6 root).getE i j).hi)
    (hok : sCheckDualChol56 sb root lam1024 = true) :
    ∃ L D y, verifyDualCholWitness56 fb (sJetToFlatJet6 root) lam1024 L D y = true := by
  unfold sCheckDualChol56 at hok
  cases hval : root.val with
  | zero | neg _ _ | mix _ _ => rw [hval] at hok; cases hok
  | pos vLo vHi =>
    rw [hval] at hok; dsimp only at hok
    have hvlo : (sJetToFlatJet6 root).v.lo = (vLo : Int) := by
      cases root <;> simp only [SJet56.val] at hval <;> subst hval <;> rfl
    have hfbA0 : fb.getA 0 = sb.a.a0 := hm.a0.symm
    have hfbA1 : fb.getA 1 = sb.a.a1 := hm.a1.symm
    have hfbA2 : fb.getA 2 = sb.a.a2 := hm.a2.symm
    have hfbA3 : fb.getA 3 = sb.a.a3 := hm.a3.symm
    have hfbA4 : fb.getA 4 = sb.a.a4 := hm.a4.symm
    have hfbA5 : fb.getA 5 = sb.a.a5 := hm.a5.symm
    have hfbW0 : fb.getW 0 = (sb.w.w0 : Int) := hm.w0.symm
    have hfbW1 : fb.getW 1 = (sb.w.w1 : Int) := hm.w1.symm
    have hfbW2 : fb.getW 2 = (sb.w.w2 : Int) := hm.w2.symm
    have hfbW3 : fb.getW 3 = (sb.w.w3 : Int) := hm.w3.symm
    have hfbW4 : fb.getW 4 = (sb.w.w4 : Int) := hm.w4.symm
    have hfbW5 : fb.getW 5 = (sb.w.w5 : Int) := hm.w5.symm
    have hgF0 : siToFQI (sJetG root).p0 = (sJetToFlatJet6 root).getG 0 := by cases root <;> rfl
    have hgF1 : siToFQI (sJetG root).p1 = (sJetToFlatJet6 root).getG 1 := by cases root <;> rfl
    have hgF2 : siToFQI (sJetG root).p2 = (sJetToFlatJet6 root).getG 2 := by cases root <;> rfl
    have hgF3 : siToFQI (sJetG root).p3 = (sJetToFlatJet6 root).getG 3 := by cases root <;> rfl
    have hgF4 : siToFQI (sJetG root).p4 = (sJetToFlatJet6 root).getG 4 := by cases root <;> rfl
    have hgF5 : siToFQI (sJetG root).p5 = (sJetToFlatJet6 root).getG 5 := by cases root <;> rfl
    have haddN : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
    have hmulN : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
    let g := sJetG root
    let e := sJetE root
    let r012 := e.r012
    let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero (fun r => r)
    let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero (fun r => r)
    let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero (fun r => r)
    -- Split the 6 `Option.casesOn ... false (fun d_k => ...)` layers
    have opt_ok : ∀ {α : Type} {o : Option α} {f : α → Bool},
        Option.casesOn o false f = true → ∃ d, o = some d ∧ f d = true := by
      intro α o f ho; cases o with | none => cases ho | some d => exact ⟨d, rfl, ho⟩
    obtain ⟨d0, hd0_eq, hok⟩ := opt_ok hok
    obtain ⟨d1, hd1_eq, hok⟩ := opt_ok hok
    obtain ⟨d2, hd2_eq, hok⟩ := opt_ok hok
    obtain ⟨d3, hd3_eq, hok⟩ := opt_ok hok
    obtain ⟨d4, hd4_eq, hok⟩ := opt_ok hok
    obtain ⟨d5, hd5_eq, hok⟩ := opt_ok hok
    have hd0 := positiveActiveDiagonal hd0_eq
    have hd1 := positiveActiveDiagonal hd1_eq
    have hd2 := positiveActiveDiagonal hd2_eq
    have hd3 := positiveActiveDiagonal hd3_eq
    have hd4 := positiveActiveDiagonal hd4_eq
    have hd5 := positiveActiveDiagonal hd5_eq
    -- Off-diagonal mid/rad equalities
    have hmr10 (h1 : sb.a.a1 = true) (h0 : sb.a.a0 = true) :=
      chol_midRadius_from_projection (sJetE_10 root) (hE 1 0 (by rw [hfbA1, h1]) (by rw [hfbA0, h0]))
    have hmr20 (h2 : sb.a.a2 = true) (h0 : sb.a.a0 = true) :=
      chol_midRadius_from_projection (sJetE_20 root) (hE 2 0 (by rw [hfbA2, h2]) (by rw [hfbA0, h0]))
    have hmr21 (h2 : sb.a.a2 = true) (h1 : sb.a.a1 = true) :=
      chol_midRadius_from_projection (sJetE_21 root) (hE 2 1 (by rw [hfbA2, h2]) (by rw [hfbA1, h1]))
    have hmr30 (h3 : sb.a.a3 = true) (h0 : sb.a.a0 = true) :=
      chol_midRadius_from_projection (sJetE_30 root) (hE 3 0 (by rw [hfbA3, h3]) (by rw [hfbA0, h0]))
    have hmr31 (h3 : sb.a.a3 = true) (h1 : sb.a.a1 = true) :=
      chol_midRadius_from_projection (sJetE_31 root) (hE 3 1 (by rw [hfbA3, h3]) (by rw [hfbA1, h1]))
    have hmr32 (h3 : sb.a.a3 = true) (h2 : sb.a.a2 = true) :=
      chol_midRadius_from_projection (sJetE_32 root) (hE 3 2 (by rw [hfbA3, h3]) (by rw [hfbA2, h2]))
    have hmr40 (h4 : sb.a.a4 = true) (h0 : sb.a.a0 = true) :=
      chol_midRadius_from_projection (sJetE_40 root) (hE 4 0 (by rw [hfbA4, h4]) (by rw [hfbA0, h0]))
    have hmr41 (h4 : sb.a.a4 = true) (h1 : sb.a.a1 = true) :=
      chol_midRadius_from_projection (sJetE_41 root) (hE 4 1 (by rw [hfbA4, h4]) (by rw [hfbA1, h1]))
    have hmr42 (h4 : sb.a.a4 = true) (h2 : sb.a.a2 = true) :=
      chol_midRadius_from_projection (sJetE_42 root) (hE 4 2 (by rw [hfbA4, h4]) (by rw [hfbA2, h2]))
    have hmr43 (h4 : sb.a.a4 = true) (h3 : sb.a.a3 = true) :=
      chol_midRadius_from_projection (sJetE_43 root) (hE 4 3 (by rw [hfbA4, h4]) (by rw [hfbA3, h3]))
    have hmr50 (h5 : sb.a.a5 = true) (h0 : sb.a.a0 = true) :=
      chol_midRadius_from_projection (sJetE_50 root) (hE 5 0 (by rw [hfbA5, h5]) (by rw [hfbA0, h0]))
    have hmr51 (h5 : sb.a.a5 = true) (h1 : sb.a.a1 = true) :=
      chol_midRadius_from_projection (sJetE_51 root) (hE 5 1 (by rw [hfbA5, h5]) (by rw [hfbA1, h1]))
    have hmr52 (h5 : sb.a.a5 = true) (h2 : sb.a.a2 = true) :=
      chol_midRadius_from_projection (sJetE_52 root) (hE 5 2 (by rw [hfbA5, h5]) (by rw [hfbA2, h2]))
    have hmr53 (h5 : sb.a.a5 = true) (h3 : sb.a.a3 = true) :=
      chol_midRadius_from_projection (sJetE_53 root) (hE 5 3 (by rw [hfbA5, h5]) (by rw [hfbA3, h3]))
    have hmr54 (h5 : sb.a.a5 = true) (h4 : sb.a.a4 = true) :=
      chol_midRadius_from_projection (sJetE_54 root) (hE 5 4 (by rw [hfbA5, h5]) (by rw [hfbA4, h4]))
    have hrad_symm : ∀ i j : Fin 6, cholHRad_56 (sJetToFlatJet6 root) j i = cholHRad_56 (sJetToFlatJet6 root) i j :=
      fun i j => by unfold cholHRad_56; rw [sJetToFlatJet6_getE_symm]
    -- Apply `sCholCheckCosts_imp` to instantiate the witness `(L, D, y)`
    refine ⟨_, _, _, sCholCheckCosts_imp sb fb hm root vLo hvlo lam1024
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      d0 d1 d2 d3 d4 d5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hd0 hd1 hd2 hd3 hd4 hd5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hok⟩
    · intro h0; simp only [h0]; have hv := siValid_of_fqi_le (by rw [hgF0]; exact hG 0 (by rw [hfbA0, h0])); unfold cholG0_56 cholRg_56; rw [← hgF0]; exact siMidRad_eq (sJetG root).p0 hv
    · intro h1; simp only [h1]; have hv := siValid_of_fqi_le (by rw [hgF1]; exact hG 1 (by rw [hfbA1, h1])); unfold cholG0_56 cholRg_56; rw [← hgF1]; exact siMidRad_eq (sJetG root).p1 hv
    · intro h2; simp only [h2]; have hv := siValid_of_fqi_le (by rw [hgF2]; exact hG 2 (by rw [hfbA2, h2])); unfold cholG0_56 cholRg_56; rw [← hgF2]; exact siMidRad_eq (sJetG root).p2 hv
    · intro h3; simp only [h3]; have hv := siValid_of_fqi_le (by rw [hgF3]; exact hG 3 (by rw [hfbA3, h3])); unfold cholG0_56 cholRg_56; rw [← hgF3]; exact siMidRad_eq (sJetG root).p3 hv
    · intro h4; simp only [h4]; have hv := siValid_of_fqi_le (by rw [hgF4]; exact hG 4 (by rw [hfbA4, h4])); unfold cholG0_56 cholRg_56; rw [← hgF4]; exact siMidRad_eq (sJetG root).p4 hv
    · intro h5; simp only [h5]; have hv := siValid_of_fqi_le (by rw [hgF5]; exact hG 5 (by rw [hfbA5, h5])); unfold cholG0_56 cholRg_56; rw [← hgF5]; exact siMidRad_eq (sJetG root).p5 hv
    · intro h0; unfold cholA_56 cholOffRad_56; simp only [h0, hfbA0, hfbW0, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, snToInt_add, snToInt_sub, siLoSN_eq]; dsimp only [snToInt]
      rw [foldl_fin6_off0, sJetE_00]; simp only [haddN, Int.natCast_add, hfbA1, hfbA2, hfbA3, hfbA4, hfbA5, hfbW1, hfbW2, hfbW3, hfbW4, hfbW5]
      have hw0 := hm.hw0 h0
      rw [cholOff_term_eq sb.a.a1 _ _ sb.w.w1 sb.w.w0 hw0 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr10 h h0).2.trans (hrad_symm 1 0)),
          cholOff_term_eq sb.a.a2 _ _ sb.w.w2 sb.w.w0 hw0 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr20 h h0).2.trans (hrad_symm 2 0)),
          cholOff_term_eq sb.a.a3 _ _ sb.w.w3 sb.w.w0 hw0 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr30 h h0).2.trans (hrad_symm 3 0)),
          cholOff_term_eq sb.a.a4 _ _ sb.w.w4 sb.w.w0 hw0 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr40 h h0).2.trans (hrad_symm 4 0)),
          cholOff_term_eq sb.a.a5 _ _ sb.w.w5 sb.w.w0 hw0 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr50 h h0).2.trans (hrad_symm 5 0))]
      rw [hmulN, Int.natCast_mul]; rfl
    · intro h1; unfold cholA_56 cholOffRad_56; simp only [h1, hfbA1, hfbW1, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, snToInt_add, snToInt_sub, siLoSN_eq]; dsimp only [snToInt]
      rw [foldl_fin6_off1, sJetE_11]; simp only [haddN, Int.natCast_add, hfbA0, hfbA2, hfbA3, hfbA4, hfbA5, hfbW0, hfbW2, hfbW3, hfbW4, hfbW5]
      have hw1 := hm.hw1 h1
      rw [cholOff_term_eq sb.a.a0 _ _ sb.w.w0 sb.w.w1 hw1 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr10 h1 h).2),
          cholOff_term_eq sb.a.a2 _ _ sb.w.w2 sb.w.w1 hw1 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr21 h h1).2.trans (hrad_symm 2 1)),
          cholOff_term_eq sb.a.a3 _ _ sb.w.w3 sb.w.w1 hw1 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr31 h h1).2.trans (hrad_symm 3 1)),
          cholOff_term_eq sb.a.a4 _ _ sb.w.w4 sb.w.w1 hw1 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr41 h h1).2.trans (hrad_symm 4 1)),
          cholOff_term_eq sb.a.a5 _ _ sb.w.w5 sb.w.w1 hw1 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr51 h h1).2.trans (hrad_symm 5 1))]
      rw [hmulN, Int.natCast_mul]; rfl
    · intro h2; unfold cholA_56 cholOffRad_56; simp only [h2, hfbA2, hfbW2, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, snToInt_add, snToInt_sub, siLoSN_eq]; dsimp only [snToInt]
      rw [foldl_fin6_off2, sJetE_22]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA3, hfbA4, hfbA5, hfbW0, hfbW1, hfbW3, hfbW4, hfbW5]
      have hw2 := hm.hw2 h2
      rw [cholOff_term_eq sb.a.a0 _ _ sb.w.w0 sb.w.w2 hw2 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr20 h2 h).2),
          cholOff_term_eq sb.a.a1 _ _ sb.w.w1 sb.w.w2 hw2 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr21 h2 h).2),
          cholOff_term_eq sb.a.a3 _ _ sb.w.w3 sb.w.w2 hw2 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr32 h h2).2.trans (hrad_symm 3 2)),
          cholOff_term_eq sb.a.a4 _ _ sb.w.w4 sb.w.w2 hw2 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr42 h h2).2.trans (hrad_symm 4 2)),
          cholOff_term_eq sb.a.a5 _ _ sb.w.w5 sb.w.w2 hw2 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr52 h h2).2.trans (hrad_symm 5 2))]
      rw [hmulN, Int.natCast_mul]; rfl
    · intro h3; unfold cholA_56 cholOffRad_56; simp only [h3, hfbA3, hfbW3, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, snToInt_add, snToInt_sub, siLoSN_eq]; dsimp only [snToInt]
      rw [foldl_fin6_off3, sJetE_33]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA2, hfbA4, hfbA5, hfbW0, hfbW1, hfbW2, hfbW4, hfbW5]
      have hw3 := hm.hw3 h3
      rw [cholOff_term_eq sb.a.a0 _ _ sb.w.w0 sb.w.w3 hw3 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr30 h3 h).2),
          cholOff_term_eq sb.a.a1 _ _ sb.w.w1 sb.w.w3 hw3 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr31 h3 h).2),
          cholOff_term_eq sb.a.a2 _ _ sb.w.w2 sb.w.w3 hw3 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr32 h3 h).2),
          cholOff_term_eq sb.a.a4 _ _ sb.w.w4 sb.w.w3 hw3 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr43 h h3).2.trans (hrad_symm 4 3)),
          cholOff_term_eq sb.a.a5 _ _ sb.w.w5 sb.w.w3 hw3 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr53 h h3).2.trans (hrad_symm 5 3))]
      rw [hmulN, Int.natCast_mul]; rfl
    · intro h4; unfold cholA_56 cholOffRad_56; simp only [h4, hfbA4, hfbW4, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, snToInt_add, snToInt_sub, siLoSN_eq]; dsimp only [snToInt]
      rw [foldl_fin6_off4, sJetE_44]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA2, hfbA3, hfbA5, hfbW0, hfbW1, hfbW2, hfbW3, hfbW5]
      have hw4 := hm.hw4 h4
      rw [cholOff_term_eq sb.a.a0 _ _ sb.w.w0 sb.w.w4 hw4 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr40 h4 h).2),
          cholOff_term_eq sb.a.a1 _ _ sb.w.w1 sb.w.w4 hw4 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr41 h4 h).2),
          cholOff_term_eq sb.a.a2 _ _ sb.w.w2 sb.w.w4 hw4 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr42 h4 h).2),
          cholOff_term_eq sb.a.a3 _ _ sb.w.w3 sb.w.w4 hw4 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr43 h4 h).2),
          cholOff_term_eq sb.a.a5 _ _ sb.w.w5 sb.w.w4 hw4 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr54 h h4).2.trans (hrad_symm 5 4))]
      rw [hmulN, Int.natCast_mul]; rfl
    · intro h5; unfold cholA_56 cholOffRad_56; simp only [h5, hfbA5, hfbW5, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, snToInt_add, snToInt_sub, siLoSN_eq]; dsimp only [snToInt]
      rw [foldl_fin6_off5, sJetE_55]; simp only [haddN, Int.natCast_add, hfbA0, hfbA1, hfbA2, hfbA3, hfbA4, hfbW0, hfbW1, hfbW2, hfbW3, hfbW4]
      have hw5 := hm.hw5 h5
      rw [cholOff_term_eq sb.a.a0 _ _ sb.w.w0 sb.w.w5 hw5 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr50 h5 h).2),
          cholOff_term_eq sb.a.a1 _ _ sb.w.w1 sb.w.w5 hw5 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr51 h5 h).2),
          cholOff_term_eq sb.a.a2 _ _ sb.w.w2 sb.w.w5 hw5 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr52 h5 h).2),
          cholOff_term_eq sb.a.a3 _ _ sb.w.w3 sb.w.w5 hw5 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr53 h5 h).2),
          cholOff_term_eq sb.a.a4 _ _ sb.w.w4 sb.w.w5 hw5 (fun h => by simp [h]) (fun h => by simp only [h]; exact (hmr54 h5 h).2)]
      rw [hmulN, Int.natCast_mul]; rfl
    · intro h1 h0; simp only [h1, h0]; exact (hmr10 h1 h0).1
    · intro h2 h0; simp only [h2, h0]; exact (hmr20 h2 h0).1
    · intro h2 h1; simp only [h2, h1]; exact (hmr21 h2 h1).1
    · intro h3 h0; simp only [h3, h0]; exact (hmr30 h3 h0).1
    · intro h3 h1; simp only [h3, h1]; exact (hmr31 h3 h1).1
    · intro h3 h2; simp only [h3, h2]; exact (hmr32 h3 h2).1
    · intro h4 h0; simp only [h4, h0]; exact (hmr40 h4 h0).1
    · intro h4 h1; simp only [h4, h1]; exact (hmr41 h4 h1).1
    · intro h4 h2; simp only [h4, h2]; exact (hmr42 h4 h2).1
    · intro h4 h3; simp only [h4, h3]; exact (hmr43 h4 h3).1
    · intro h5 h0; simp only [h5, h0]; exact (hmr50 h5 h0).1
    · intro h5 h1; simp only [h5, h1]; exact (hmr51 h5 h1).1
    · intro h5 h2; simp only [h5, h2]; exact (hmr52 h5 h2).1
    · intro h5 h3; simp only [h5, h3]; exact (hmr53 h5 h3).1
    · intro h5 h4; simp only [h5, h4]; exact (hmr54 h5 h4).1
    · intro h1; simp only [h1]; exact p_pair_eq sb.a.a0 _ _
    · intro h2; simp only [h2]; exact p_pair_eq sb.a.a0 _ _
    · intro h2; simp only [h2]; exact p_pair_eq sb.a.a1 _ _
    · intro h3; simp only [h3]; exact p_pair_eq sb.a.a0 _ _
    · intro h3; simp only [h3]; exact p_pair_eq sb.a.a1 _ _
    · intro h3; simp only [h3]; exact p_pair_eq sb.a.a2 _ _
    · intro h4; simp only [h4]; exact p_pair_eq sb.a.a0 _ _
    · intro h4; simp only [h4]; exact p_pair_eq sb.a.a1 _ _
    · intro h4; simp only [h4]; exact p_pair_eq sb.a.a2 _ _
    · intro h4; simp only [h4]; exact p_pair_eq sb.a.a3 _ _
    · intro h5; simp only [h5]; exact p_pair_eq sb.a.a0 _ _
    · intro h5; simp only [h5]; exact p_pair_eq sb.a.a1 _ _
    · intro h5; simp only [h5]; exact p_pair_eq sb.a.a2 _ _
    · intro h5; simp only [h5]; exact p_pair_eq sb.a.a3 _ _
    · intro h5; simp only [h5]; exact p_pair_eq sb.a.a4 _ _

theorem sCheckDualChol56_imp {b : CBox6} {root : SJet56} {lam1024 : Fin 6 → Nat}
    (hv : boxValidB b.lo b.hi = true)
    (hG : ∀ i : Fin 6, (mkFlatBox56 b).getA i = true →
      ((sJetToFlatJet6 root).getG i).lo ≤ ((sJetToFlatJet6 root).getG i).hi)
    (hE : ∀ i j : Fin 6, (mkFlatBox56 b).getA i = true → (mkFlatBox56 b).getA j = true →
      ((sJetToFlatJet6 root).getE i j).lo ≤ ((sJetToFlatJet6 root).getE i j).hi)
    (hok : sCheckDualChol56 (mkSBox56 b) root lam1024 = true) :
    ∃ L D y, verifyDualCholWitness56 (mkFlatBox56 b) (sJetToFlatJet6 root) lam1024 L D y = true :=
  sCheckDualChol56_imp_aux (mkSBox56 b) (mkFlatBox56 b) (mkSBox56_matches_mkFlatBox56 hv) root lam1024 hG hE hok

end Kepler.Nli.Engines.LpCompact
