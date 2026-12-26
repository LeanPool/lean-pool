/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.CayleyNondiagonalizability.FieldPrelims
public import Mathlib.Tactic.Group

/-!
# The projective-line action of PSL₂

Develops the action on the projective line and its formulas for unipotent matrices.
-/

@[expose] public section

namespace Razafimahatratra2612

/-- The special linear group of two by two matrices over the coefficient ring. -/
abbrev SL2 (F : Type*) [CommRing F] : Type _ :=
  Matrix.SpecialLinearGroup (Fin 2) F

/-- The projective line, with `none` representing its point at infinity. -/
abbrev PG1 (F : Type*) : Type _ := Option F

section SL2Basics

variable {F : Type*} [Field F]

@[simp] lemma sl2_mul_val (A B : SL2 F) : (A * B).1 = A.1 * B.1 := rfl
@[simp] lemma sl2_one_val : ((1 : SL2 F)).1 = 1 := rfl

lemma det_sl2 (M : SL2 F) : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact M.2

/-- Negate a determinant-one matrix of size two. -/
def negSL (M : SL2 F) : SL2 F :=
  ⟨-M.1, by simp [Matrix.det_fin_two, det_sl2 M]⟩

lemma negSL_val (M : SL2 F) : (negSL M).1 = -M.1 := rfl

lemma negSL_negSL (M : SL2 F) : negSL (negSL M) = M := by
  ext i j; simp [negSL]

lemma negSL_one_mul (M : SL2 F) : negSL (1 : SL2 F) * M = negSL M := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) F) * M.1 = -M.1
  simp

lemma mul_negSL_one (M : SL2 F) : M * negSL (1 : SL2 F) = negSL M := by
  apply Subtype.ext
  change M.1 * (-1 : Matrix (Fin 2) (Fin 2) F) = -M.1
  simp

lemma negSL_ne_self (h2 : (2 : F) ≠ 0) (M : SL2 F) : negSL M ≠ M := by
  intro h
  have h00 : -M.1 0 0 = M.1 0 0 := congrArg (fun X : SL2 F => X.1 0 0) h
  have h01 : -M.1 0 1 = M.1 0 1 := congrArg (fun X : SL2 F => X.1 0 1) h
  have ha : M.1 0 0 = 0 := by
    have : (2 : F) * M.1 0 0 = 0 := by linear_combination -h00
    exact (mul_eq_zero.mp this).resolve_left h2
  have hb : M.1 0 1 = 0 := by
    have : (2 : F) * M.1 0 1 = 0 := by linear_combination -h01
    exact (mul_eq_zero.mp this).resolve_left h2
  have hd := det_sl2 M
  rw [ha, hb] at hd
  simp at hd

lemma sl2_inv_val (M : SL2 F) :
    (M⁻¹).1 = !![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0] := by
  let N : SL2 F := ⟨!![M.1 1 1, -M.1 0 1; -M.1 1 0, M.1 0 0], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hd := det_sl2 M
    linear_combination hd⟩
  have hMN : M * N = 1 := by
    apply Subtype.ext
    ext i j
    change (M.1 * N.1) i j = (1 : Matrix (Fin 2) (Fin 2) F) i j
    have hd := det_sl2 M
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  have hinv : M⁻¹ = N := inv_eq_of_mul_eq_one_right hMN
  rw [hinv]

lemma mem_center_sl2_iff (M : SL2 F) :
    M ∈ Subgroup.center (SL2 F) ↔ M = 1 ∨ M = negSL 1 := by
  constructor
  · intro hM
    have hcomm := Subgroup.mem_center_iff.mp hM
    let u1 : SL2 F := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let u2 : SL2 F := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hc1 := hcomm u1
    have hc2 := hcomm u2
    have e10 : (u1.1 * M.1) 1 1 = (M.1 * u1.1) 1 1 := congrArg (fun X : SL2 F => X.1 1 1) hc1
    have e01 : (u1.1 * M.1) 0 1 = (M.1 * u1.1) 0 1 := congrArg (fun X : SL2 F => X.1 0 1) hc1
    have e00 : (u2.1 * M.1) 0 0 = (M.1 * u2.1) 0 0 := congrArg (fun X : SL2 F => X.1 0 0) hc2
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e10 e01 e00
    change 0 * M.1 0 1 + 1 * M.1 1 1 = M.1 1 0 * 1 + M.1 1 1 * 1 at e10
    change 1 * M.1 0 1 + 1 * M.1 1 1 = M.1 0 0 * 1 + M.1 0 1 * 1 at e01
    change 1 * M.1 0 0 + 0 * M.1 1 0 = M.1 0 0 * 1 + M.1 0 1 * 1 at e00
    have hc : M.1 1 0 = 0 := by linear_combination -e10
    have had : M.1 0 0 = M.1 1 1 := by linear_combination -e01
    have hb : M.1 0 1 = 0 := by linear_combination -e00
    have hsq : M.1 0 0 * M.1 0 0 = 1 := by
      have hd := det_sl2 M
      rw [← had, hb, hc] at hd
      simpa using hd
    have hfac : (M.1 0 0 - 1) * (M.1 0 0 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · left
      have ha1 : M.1 0 0 = 1 := sub_eq_zero.mp h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha1, ← had, hb, hc]
    · right
      have ham1 : M.1 0 0 = -1 := eq_neg_of_add_eq_zero_left hm1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [negSL, ham1, ← had, hb, hc]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro g
      rw [mul_negSL_one, negSL_one_mul]

lemma psl2_mk_eq_iff (A B : SL2 F) :
    (QuotientGroup.mk A : PSL2 F) = QuotientGroup.mk B ↔ A = B ∨ A = negSL B := by
  rw [QuotientGroup.eq, mem_center_sl2_iff]
  constructor
  · rintro (h | h)
    · left; exact inv_mul_eq_one.mp h
    · right
      have hB : B = A * negSL 1 := by
        calc B = A * (A⁻¹ * B) := by group
          _ = A * negSL 1 := by rw [h]
      rw [mul_negSL_one] at hB
      rw [hB, negSL_negSL]
  · rintro (rfl | rfl)
    · left; exact inv_mul_cancel A
    · right
      calc (negSL B)⁻¹ * B = (B * negSL 1)⁻¹ * B := by rw [mul_negSL_one]
        _ = (negSL 1)⁻¹ * B⁻¹ * B := by rw [mul_inv_rev]
        _ = (negSL 1)⁻¹ := by group
        _ = negSL 1 := by
            apply inv_eq_of_mul_eq_one_right
            rw [negSL_one_mul, negSL_negSL]

end SL2Basics

section MobiusAction

variable {F : Type*} [Field F] [DecidableEq F]

/-- The fractional linear action of a determinant-one matrix on the projective line. -/
def slAct (M : SL2 F) (P : PG1 F) : PG1 F :=
  let a := M.1 0 0
  let b := M.1 0 1
  let c := M.1 1 0
  let d := M.1 1 1
  match P with
  | none => if c = 0 then none else some (a / c)
  | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))

lemma slAct_one (P : PG1 F) : slAct (1 : SL2 F) P = P := by
  cases P with
  | none => simp [slAct]
  | some x => simp [slAct]

lemma slAct_negSL (M : SL2 F) (P : PG1 F) : slAct (negSL M) P = slAct M P := by
  cases P with
  | none =>
    simp only [slAct, negSL, Matrix.neg_apply, neg_eq_zero, neg_div_neg_eq]
  | some x =>
    simp only [slAct, negSL, Matrix.neg_apply]
    have hd : -M.1 1 0 * x + -M.1 1 1 = -(M.1 1 0 * x + M.1 1 1) := by ring
    have hn : -M.1 0 0 * x + -M.1 0 1 = -(M.1 0 0 * x + M.1 0 1) := by ring
    simp only [hd, hn, neg_eq_zero, neg_div_neg_eq]

lemma slAct_mul (M N : SL2 F) (P : PG1 F) : slAct (M * N) P = slAct M (slAct N P) := by
  have hN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := det_sl2 N
  have hMN00 : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 := by
    change (M.1 * N.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hMN01 : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1 := by
    change (M.1 * N.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hMN10 : (M * N).1 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
    change (M.1 * N.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hMN11 : (M * N).1 1 1 = M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1 := by
    change (M.1 * N.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases P with
  | none =>
    simp only [slAct, hMN00, hMN10]
    by_cases hg : N.1 1 0 = 0
    · have he : N.1 0 0 ≠ 0 := by
        intro he0; rw [he0, hg] at hN; simp at hN
      simp only [hg, mul_zero, add_zero, ↓reduceIte, mul_eq_zero, he, or_false]
      by_cases hc : M.1 1 0 = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte, Option.some.injEq]
        field_simp
    · simp only [hg, ↓reduceIte]
      have hden : M.1 1 0 * (N.1 0 0 / N.1 1 0) + M.1 1 1 =
          (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) / N.1 1 0 := by field_simp
      simp only [hden, div_eq_zero_iff, hg, or_false]
      by_cases hce : M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 = 0
      · simp [hce]
      · simp only [hce, ↓reduceIte, Option.some.injEq]
        field_simp
  | some x =>
    simp only [slAct, hMN00, hMN01, hMN10, hMN11]
    have hnum_eq : (M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0) * x +
        (M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 1 1) =
        M.1 0 0 * (N.1 0 0 * x + N.1 0 1) + M.1 0 1 * (N.1 1 0 * x + N.1 1 1) := by ring
    have hden_eq : (M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0) * x +
        (M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1) =
        M.1 1 0 * (N.1 0 0 * x + N.1 0 1) + M.1 1 1 * (N.1 1 0 * x + N.1 1 1) := by ring
    rw [hnum_eq, hden_eq]
    by_cases hgx : N.1 1 0 * x + N.1 1 1 = 0
    · have hex : N.1 0 0 * x + N.1 0 1 ≠ 0 := by
        intro h0
        have : -1 = N.1 1 0 * (N.1 0 0 * x + N.1 0 1) - N.1 0 0 * (N.1 1 0 * x + N.1 1 1) := by
          linear_combination hN
        rw [h0, hgx] at this
        simp at this
      simp only [hgx, mul_zero, add_zero, ↓reduceIte, mul_eq_zero, hex, or_false]
      by_cases hc : M.1 1 0 = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte, Option.some.injEq]
        field_simp
    · simp only [hgx, ↓reduceIte]
      have hden : M.1 1 0 * ((N.1 0 0 * x + N.1 0 1) / (N.1 1 0 * x + N.1 1 1)) + M.1 1 1 =
          (M.1 1 0 * (N.1 0 0 * x + N.1 0 1) + M.1 1 1 * (N.1 1 0 * x + N.1 1 1)) /
            (N.1 1 0 * x + N.1 1 1) := by
        rw [mul_div_assoc', div_add' _ _ _ hgx]
      simp only [hden, div_eq_zero_iff, hgx, or_false]
      by_cases hcd : M.1 1 0 * (N.1 0 0 * x + N.1 0 1) + M.1 1 1 * (N.1 1 0 * x + N.1 1 1) = 0
      · simp [hcd]
      · simp only [hcd, ↓reduceIte, Option.some.injEq]
        have hnum : M.1 0 0 * ((N.1 0 0 * x + N.1 0 1) / (N.1 1 0 * x + N.1 1 1)) + M.1 0 1 =
            (M.1 0 0 * (N.1 0 0 * x + N.1 0 1) + M.1 0 1 * (N.1 1 0 * x + N.1 1 1)) /
              (N.1 1 0 * x + N.1 1 1) := by
          rw [mul_div_assoc', div_add' _ _ _ hgx]
        rw [hnum, div_div_div_cancel_right₀ hgx]

/-- The projective-line action of the special linear group as a permutation representation. -/
def slPerm (F : Type*) [Field F] [DecidableEq F] : SL2 F →* Equiv.Perm (PG1 F) where
  toFun M :=
    { toFun := slAct M
      invFun := slAct M⁻¹
      left_inv := fun P => by rw [← slAct_mul, inv_mul_cancel, slAct_one]
      right_inv := fun P => by rw [← slAct_mul, mul_inv_cancel, slAct_one] }
  map_one' := Equiv.ext fun P => slAct_one P
  map_mul' M N := Equiv.ext fun P => slAct_mul M N P

/-- The permutation representation of the projective special linear group. -/
def pslPerm (F : Type*) [Field F] [DecidableEq F] : PSL2 F →* Equiv.Perm (PG1 F) :=
  QuotientGroup.lift (Subgroup.center (SL2 F)) (slPerm F) (by
    intro M hM
    rcases (mem_center_sl2_iff M).mp hM with rfl | rfl
    · exact map_one (slPerm F)
    · exact Equiv.ext fun P => (slAct_negSL 1 P).trans (slAct_one P))

lemma pslPerm_mk (M : SL2 F) (P : PG1 F) :
    pslPerm F (QuotientGroup.mk M) P = slAct M P := rfl

end MobiusAction

section StandardElements

variable {F : Type*} [Field F]

/-- The upper triangular unipotent matrix with the given off-diagonal entry. -/
def hPowSL (r : F) : SL2 F :=
  ⟨!![1, r; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The projective special linear class of the upper triangular unipotent matrix. -/
def hPow (r : F) : PSL2 F :=
  QuotientGroup.mk (hPowSL r)

lemma hPowSL_zero : hPowSL (0 : F) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hPowSL]

lemma hPowSL_one : hPowSL (1 : F) = hSL F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hPowSL, hSL]

lemma hPowSL_add (r s : F) : hPowSL (r + s) = hPowSL r * hPowSL s := by
  apply Subtype.ext
  ext i j
  change (hPowSL (r + s)).1 i j = ((hPowSL r).1 * (hPowSL s).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [hPowSL, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma hPowSL_neg (r : F) : (hPowSL r)⁻¹ = hPowSL (-r) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← hPowSL_add, add_neg_cancel, hPowSL_zero]

lemma hPow_zero : hPow (0 : F) = 1 := by
  rw [hPow, hPowSL_zero]; rfl

lemma hPow_one : hPow (1 : F) = hElem F := by
  rw [hPow, hPowSL_one]; rfl

lemma hPow_add (r s : F) : hPow (r + s) = hPow r * hPow s := by
  rw [hPow, hPow, hPow, hPowSL_add]; rfl

lemma hPow_neg (r : F) : (hPow r)⁻¹ = hPow (-r) := by
  rw [hPow, hPow, ← QuotientGroup.mk_inv, hPowSL_neg]

lemma hPow_npow (n : ℕ) : (hElem F) ^ n = hPow (n : F) := by
  induction n with
  | zero => simp [hPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← hPow_one, ← hPow_add, Nat.cast_succ]

lemma hPow_zpow (n : ℤ) : (hElem F) ^ n = hPow (n : F) := by
  cases n with
  | ofNat k =>
    simpa using hPow_npow (F := F) k
  | negSucc k =>
    simp only [zpow_negSucc, hPow_npow, hPow_neg, Int.cast_negSucc]

lemma pslPerm_hPow_none [DecidableEq F] (r : F) :
    pslPerm F (hPow r) none = none := by
  rw [hPow, pslPerm_mk]
  simp [slAct, hPowSL]

lemma pslPerm_hPow_some [DecidableEq F] (r x : F) :
    pslPerm F (hPow r) (some x) = some (x + r) := by
  rw [hPow, pslPerm_mk]
  simp [slAct, hPowSL]

lemma pslPerm_hPow_fix_iff [DecidableEq F] {r : F} (hr : r ≠ 0) (P : PG1 F) :
    pslPerm F (hPow r) P = P ↔ P = none := by
  cases P with
  | none => simp [pslPerm_hPow_none]
  | some x =>
    simp only [pslPerm_hPow_some, Option.some.injEq, reduceCtorEq, iff_false]
    intro h
    exact hr (by linear_combination h)

/-- The determinant-one upper triangular matrix specified by a unit and a field element. -/
def bMat (a : Fˣ) (b : F) : SL2 F :=
  ⟨!![(a : F), b; 0, (a⁻¹ : Fˣ)], by simp [Matrix.det_fin_two]⟩

/-- The projective special linear class of the specified upper triangular matrix. -/
def bElem (a : Fˣ) (b : F) : PSL2 F :=
  QuotientGroup.mk (bMat a b)

lemma pslPerm_bElem_none [DecidableEq F] (a : Fˣ) (b : F) :
    pslPerm F (bElem a b) none = none := by
  rw [bElem, pslPerm_mk]
  simp [slAct, bMat]

lemma pslPerm_bElem_some [DecidableEq F] (a : Fˣ) (b x : F) :
    pslPerm F (bElem a b) (some x) = some ((a : F) ^ 2 * x + (a : F) * b) := by
  rw [bElem, pslPerm_mk]
  have ha0 : (a : F) ≠ 0 := Units.ne_zero a
  have ha_inv : ((a⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero a⁻¹
  simp only [slAct, bMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, ha_inv, ↓reduceIte,
    Option.some.injEq]
  rw [Units.val_inv_eq_inv_val]
  field_simp

lemma mem_BInf_iff [DecidableEq F] (g : PSL2 F) :
    pslPerm F g none = none ↔ ∃ (a : Fˣ) (b : F), g = bElem a b := by
  constructor
  · intro hg
    rcases QuotientGroup.mk_surjective g with ⟨M, rfl⟩
    simp only [pslPerm_mk, slAct] at hg
    have hc : M.1 1 0 = 0 := by
      by_contra hne
      simp [hne] at hg
    have hd := det_sl2 M
    rw [hc, mul_zero, sub_zero] at hd
    have ha0 : M.1 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact zero_ne_one hd
    let a : Fˣ := Units.mk0 (M.1 0 0) ha0
    have hd_eq : M.1 1 1 = (a⁻¹ : Fˣ) := by
      rw [Units.val_inv_eq_inv_val]
      exact eq_inv_of_mul_eq_one_right hd
    refine ⟨a, M.1 0 1, ?_⟩
    apply congrArg QuotientGroup.mk
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bMat, a, hc, hd_eq]
  · rintro ⟨a, b, rfl⟩
    exact pslPerm_bElem_none a b

lemma bElem_eq_iff (a₁ a₂ : Fˣ) (b₁ b₂ : F) :
    bElem a₁ b₁ = bElem a₂ b₂ ↔ (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = -a₂ ∧ b₁ = -b₂) := by
  rw [bElem, bElem, psl2_mk_eq_iff]
  constructor
  · rintro (h | h)
    · left
      have h00 : (a₁ : F) = a₂ := congrArg (fun X : SL2 F => X.1 0 0) h
      have h01 : b₁ = b₂ := congrArg (fun X : SL2 F => X.1 0 1) h
      exact ⟨Units.ext h00, h01⟩
    · right
      have h00 : (a₁ : F) = -(a₂ : F) := congrArg (fun X : SL2 F => X.1 0 0) h
      have h01 : b₁ = -b₂ := congrArg (fun X : SL2 F => X.1 0 1) h
      exact ⟨Units.ext h00, h01⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; rfl
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [bMat, negSL]

end StandardElements

section TransitivityAndCard

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
lemma psl2_transitive (P : PG1 F) : ∃ g : PSL2 F, pslPerm F g none = P := by
  cases P with
  | none => exact ⟨1, by simp⟩
  | some x =>
    let M : SL2 F := ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨QuotientGroup.mk M, ?_⟩
    rw [pslPerm_mk]
    simp [slAct, M]

omit [Fintype F] in
lemma psl2_two_transitive {P₁ P₂ Q₁ Q₂ : PG1 F} (hP : P₁ ≠ P₂) (hQ : Q₁ ≠ Q₂) :
    ∃ g : PSL2 F, pslPerm F g P₁ = Q₁ ∧ pslPerm F g P₂ = Q₂ := by
  have to_std : ∀ (A B : PG1 F), A ≠ B →
      ∃ g : PSL2 F, pslPerm F g A = none ∧ pslPerm F g B = some 0 := by
    intro A B hAB
    rcases psl2_transitive A with ⟨g₁, hg₁⟩
    have hg₁' : pslPerm F g₁⁻¹ A = none := by
      rw [← hg₁, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hBne : pslPerm F g₁⁻¹ B ≠ none := by
      intro h0
      apply hAB
      exact (pslPerm F g₁⁻¹).injective (hg₁'.trans h0.symm)
    cases hB : pslPerm F g₁⁻¹ B with
    | none => exact (hBne hB).elim
    | some x =>
      refine ⟨hPow (-x) * g₁⁻¹, ?_, ?_⟩
      · rw [map_mul, Equiv.Perm.mul_apply, hg₁', pslPerm_hPow_none]
      · rw [map_mul, Equiv.Perm.mul_apply, hB, pslPerm_hPow_some, add_neg_cancel]
  rcases to_std P₁ P₂ hP with ⟨gP, hgP1, hgP2⟩
  rcases to_std Q₁ Q₂ hQ with ⟨gQ, hgQ1, hgQ2⟩
  refine ⟨gQ⁻¹ * gP, ?_, ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, hgP1, ← hgQ1, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one]; rfl
  · rw [map_mul, Equiv.Perm.mul_apply, hgP2, ← hgQ2, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one]; rfl

lemma card_BInf (hq : Fintype.card F % 4 = 3) [Fintype (PSL2 F)] :
    2 * (Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)).card =
      Fintype.card F * (Fintype.card F - 1) := by
  classical
  set B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  have hfib : ∑ g ∈ B, (Finset.univ.filter (fun p : Fˣ × F => bElem p.1 p.2 = g)).card =
      Fintype.card (Fˣ × F) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, B]
      exact ⟨fun _ => trivial, fun _ => ⟨bElem p.1 p.2, pslPerm_bElem_none p.1 p.2, rfl⟩⟩
    · intro g₁ _ g₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
  have htwo : ∀ g ∈ B, (Finset.univ.filter (fun p : Fˣ × F => bElem p.1 p.2 = g)).card = 2 := by
    intro g hg
    have hg' : pslPerm F g none = none := (Finset.mem_filter.mp hg).2
    rcases (mem_BInf_iff g).mp hg' with ⟨a, b, rfl⟩
    have hset : Finset.univ.filter (fun p : Fˣ × F => bElem p.1 p.2 = bElem a b) =
        {(a, b), (-a, -b)} := by
      ext ⟨a', b'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, bElem_eq_iff]
    rw [hset, Finset.card_pair]
    intro heq
    have ha : (a : F) = -(a : F) := congrArg (fun p : Fˣ × F => (p.1 : F)) heq
    have : (2 : F) * (a : F) = 0 := by linear_combination ha
    exact Units.ne_zero a ((mul_eq_zero.mp this).resolve_left h2)
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  rw [hfib, Fintype.card_prod, Fintype.card_units, mul_comm]

omit [Fintype F] in
/-- Every fiber of the orbit map at infinity has the cardinality of its stabilizer. -/
lemma card_pslPerm_none_fiber [Fintype (PSL2 F)] (P : PG1 F) :
    (Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = P)).card =
      (Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)).card := by
  classical
  let B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  change _ = B.card
  rcases psl2_transitive P with ⟨g₀, hg₀⟩
  refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [map_mul, Equiv.Perm.mul_apply, hg, ← hg₀, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one]; rfl
  · intro g₁ _ g₂ _ h
    exact mul_left_cancel h
  · intro b hb
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨g₀ * b, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_mul, Equiv.Perm.mul_apply, hb, hg₀]

omit [DecidableEq F] in
lemma card_psl2 (hq : Fintype.card F % 4 = 3) [Fintype (PSL2 F)] :
    2 * Fintype.card (PSL2 F) = Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  classical
  set B := Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)
  have hfib : ∑ P : PG1 F, (Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = P)).card =
      Fintype.card (PSL2 F) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨pslPerm F g none, rfl⟩⟩
    · intro P₁ _ P₂ _ hne
      exact Finset.disjoint_filter.mpr fun g _ h1 h2 => hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl (fun P _ => card_pslPerm_none_fiber P),
    Finset.sum_const, Finset.card_univ,
    Fintype.card_option, smul_eq_mul] at hfib
  have hB := card_BInf hq
  have hq1 : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
  have hq2 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  zify [hq1, hq2] at hB hfib ⊢
  nlinarith

lemma card_BInf_rat (hq : Fintype.card F % 4 = 3) [Fintype (PSL2 F)] :
    ((Finset.univ.filter (fun g : PSL2 F => pslPerm F g none = none)).card : ℚ) =
      (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2 := by
  classical
  have h := card_BInf hq
  have h1 : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
  have hq' := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast [Nat.cast_sub h1] at hq'
  linarith

omit [DecidableEq F] in
lemma card_psl2_rat (hq : Fintype.card F % 4 = 3) [Fintype (PSL2 F)] :
    (Fintype.card (PSL2 F) : ℚ) =
      (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) ^ 2 - 1) / 2 := by
  classical
  have h := card_psl2 hq
  have h1 : 1 ≤ Fintype.card F ^ 2 := by have := card_ge_three hq; nlinarith
  have hq' := congrArg (fun n : ℕ => (n : ℚ)) h
  push_cast [Nat.cast_sub h1] at hq'
  linarith

lemma card_stab_two_points (hq : Fintype.card F % 4 = 3) [Fintype (PSL2 F)]
    {P₁ P₂ Q₁ Q₂ : PG1 F} (hP : P₁ ≠ P₂) (hQ : Q₁ ≠ Q₂) :
    2 * (Finset.univ.filter (fun g : PSL2 F => pslPerm F g P₁ = Q₁ ∧ pslPerm F g P₂ = Q₂)).card =
      Fintype.card F - 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod4 hq
  rcases psl2_two_transitive (P₁ := none) (P₂ := some 0) (Q₁ := P₁) (Q₂ := P₂)
    (by simp) hP with ⟨gP, hgP1, hgP2⟩
  rcases psl2_two_transitive (P₁ := none) (P₂ := some 0) (Q₁ := Q₁) (Q₂ := Q₂)
    (by simp) hQ with ⟨gQ, hgQ1, hgQ2⟩
  set S₀ := Finset.univ.filter
    (fun g : PSL2 F => pslPerm F g none = none ∧ pslPerm F g (some 0) = some 0)
  have hcard_eq :
      (Finset.univ.filter (fun g : PSL2 F => pslPerm F g P₁ = Q₁ ∧ pslPerm F g P₂ = Q₂)).card =
        S₀.card := by
    refine Finset.card_bij (fun g _ => gQ⁻¹ * g * gP) ?_ ?_ ?_
    · intro g hg
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      constructor
      · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgP1, hg.1, ← hgQ1,
          ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgP2, hg.2, ← hgQ2,
          ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel (mul_right_cancel h)
    · intro k hk
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨gQ * k * gP⁻¹, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · have hgP1' : pslPerm F gP⁻¹ P₁ = none := by
          rw [← hgP1, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgP1', hk.1, hgQ1]
      · have hgP2' : pslPerm F gP⁻¹ P₂ = some 0 := by
          rw [← hgP2, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgP2', hk.2, hgQ2]
  rw [hcard_eq]
  have hfib : ∑ g ∈ S₀, (Finset.univ.filter (fun a : Fˣ => bElem a 0 = g)).card =
      Fintype.card Fˣ := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S₀]
      refine ⟨fun _ => trivial, fun _ => ⟨bElem a 0, ⟨pslPerm_bElem_none a 0, ?_⟩, rfl⟩⟩
      simp [pslPerm_bElem_some]
    · intro g₁ _ g₂ _ hne
      exact Finset.disjoint_filter.mpr fun a _ h1 h2 => hne (h1.symm.trans h2)
  have htwo : ∀ g ∈ S₀, (Finset.univ.filter (fun a : Fˣ => bElem a 0 = g)).card = 2 := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    rcases (mem_BInf_iff g).mp hg'.1 with ⟨a, b, rfl⟩
    have hb0 : b = 0 := by
      have h0 := hg'.2
      rw [pslPerm_bElem_some] at h0
      simp only [mul_zero, zero_add, Option.some.injEq] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Units.ne_zero a)
    subst hb0
    have hset : Finset.univ.filter (fun a' : Fˣ => bElem a' 0 = bElem a 0) = {a, -a} := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, bElem_eq_iff, neg_zero, and_true]
    rw [hset, Finset.card_pair]
    intro heq
    have ha : (a : F) = -(a : F) := congrArg (fun u : Fˣ => (u : F)) heq
    have : (2 : F) * (a : F) = 0 := by linear_combination ha
    exact Units.ne_zero a ((mul_eq_zero.mp this).resolve_left h2)
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  rw [hfib, Fintype.card_units]

omit [Fintype F] in
lemma psl2_stab_three_unique {P₁ P₂ P₃ : PG1 F} (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃)
    {g₁ g₂ : PSL2 F} (h₁ : pslPerm F g₁ P₁ = pslPerm F g₂ P₁)
    (h₂ : pslPerm F g₁ P₂ = pslPerm F g₂ P₂) (h₃ : pslPerm F g₁ P₃ = pslPerm F g₂ P₃) :
    g₁ = g₂ := by
  suffices h : g₂⁻¹ * g₁ = 1 by
    calc g₁ = g₂ * (g₂⁻¹ * g₁) := by group
      _ = g₂ * 1 := by rw [h]
      _ = g₂ := mul_one g₂
  set k := g₂⁻¹ * g₁
  have hk1 : pslPerm F k P₁ = P₁ := by
    simp only [k, map_mul, Equiv.Perm.mul_apply, h₁]
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hk2 : pslPerm F k P₂ = P₂ := by
    simp only [k, map_mul, Equiv.Perm.mul_apply, h₂]
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hk3 : pslPerm F k P₃ = P₃ := by
    simp only [k, map_mul, Equiv.Perm.mul_apply, h₃]
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  rcases psl2_two_transitive (P₁ := P₁) (P₂ := P₂) (Q₁ := none) (Q₂ := some 0) h12 (by simp)
    with ⟨c, hc1, hc2⟩
  set k' := c * k * c⁻¹
  have hk'1 : pslPerm F k' none = none := by
    simp only [k', map_mul, Equiv.Perm.mul_apply]
    have : pslPerm F c⁻¹ none = P₁ := by
      rw [← hc1, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [this, hk1, hc1]
  have hk'2 : pslPerm F k' (some 0) = some 0 := by
    simp only [k', map_mul, Equiv.Perm.mul_apply]
    have : pslPerm F c⁻¹ (some 0) = P₂ := by
      rw [← hc2, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [this, hk2, hc2]
  have hP3_ne : pslPerm F c P₃ ≠ none ∧ pslPerm F c P₃ ≠ some 0 := by
    constructor
    · intro h0; exact h13 ((pslPerm F c).injective (hc1.trans h0.symm))
    · intro h0; exact h23 ((pslPerm F c).injective (hc2.trans h0.symm))
  cases hc3 : pslPerm F c P₃ with
  | none => exact (hP3_ne.1 hc3).elim
  | some x =>
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; exact hP3_ne.2 hc3
    have hk'3 : pslPerm F k' (some x) = some x := by
      simp only [k', map_mul, Equiv.Perm.mul_apply]
      have : pslPerm F c⁻¹ (some x) = P₃ := by
        rw [← hc3, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [this, hk3, hc3]
    rcases (mem_BInf_iff k').mp hk'1 with ⟨a, b, hk'eq⟩
    rw [hk'eq, pslPerm_bElem_some] at hk'2 hk'3
    simp only [mul_zero, zero_add, Option.some.injEq] at hk'2
    have hb0 : b = 0 := (mul_eq_zero.mp hk'2).resolve_left (Units.ne_zero a)
    subst hb0
    simp only [mul_zero, add_zero, Option.some.injEq] at hk'3
    have ha2 : (a : F) ^ 2 = 1 := mul_right_cancel₀ hx0 (by simpa using hk'3)
    have hfac : ((a : F) - 1) * ((a : F) + 1) = 0 := by linear_combination ha2
    have hk'one : k' = 1 := by
      rw [hk'eq, show (1 : PSL2 F) = bElem 1 0 by
        apply congrArg QuotientGroup.mk
        ext i j; fin_cases i <;> fin_cases j <;> simp [bMat]]
      rw [bElem_eq_iff]
      rcases mul_eq_zero.mp hfac with h1 | hm1
      · left; exact ⟨Units.ext (sub_eq_zero.mp h1), rfl⟩
      · right; exact ⟨Units.ext (eq_neg_of_add_eq_zero_left hm1), by simp⟩
    calc k = c⁻¹ * k' * c := by simp only [k']; group
      _ = c⁻¹ * 1 * c := by rw [hk'one]
      _ = 1 := by group

omit [Fintype F] in
lemma psl2_exists_BInf_two_some_iff {P₂ P₃ Q₂ Q₃ : F} (h23 : P₂ ≠ P₃) :
    (∃ g : PSL2 F, pslPerm F g none = none ∧
        pslPerm F g (some P₂) = some Q₂ ∧ pslPerm F g (some P₃) = some Q₃) ↔
      (Q₂ ≠ Q₃ ∧ IsSquare ((Q₃ - Q₂) / (P₃ - P₂))) := by
  have hP : P₃ - P₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  constructor
  · rintro ⟨g, hinf, h2, h3⟩
    rcases (mem_BInf_iff g).mp hinf with ⟨a, b, rfl⟩
    rw [pslPerm_bElem_some, Option.some.injEq] at h2 h3
    have hdiff : Q₃ - Q₂ = (a : F) ^ 2 * (P₃ - P₂) := by linear_combination h2 - h3
    refine ⟨?_, ?_⟩
    · intro hQ
      have h0 : (a : F) ^ 2 * (P₃ - P₂) = 0 := by rw [← hdiff, hQ, sub_self]
      exact pow_ne_zero 2 (Units.ne_zero a) ((mul_eq_zero.mp h0).resolve_right hP)
    · refine ⟨(a : F), ?_⟩
      rw [hdiff, mul_div_cancel_right₀ _ hP, sq]
  · rintro ⟨hQ, ⟨s, hs⟩⟩
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hs
      have := (div_eq_zero_iff.mp hs).resolve_right hP
      exact hQ (sub_eq_zero.mp this).symm
    let a : Fˣ := Units.mk0 s hs0
    let b : F := (a : F)⁻¹ * (Q₂ - (a : F) ^ 2 * P₂)
    refine ⟨bElem a b, pslPerm_bElem_none a b, ?_, ?_⟩
    · rw [pslPerm_bElem_some, Option.some.injEq]
      simp only [b, a, Units.val_mk0]
      field_simp
      ring
    · rw [pslPerm_bElem_some, Option.some.injEq]
      have hdiff : Q₃ - Q₂ = s * s * (P₃ - P₂) := by
        rw [← hs, div_mul_cancel₀ _ hP]
      simp only [b, a, Units.val_mk0]
      field_simp
      linear_combination -hdiff

omit [Fintype F] in
lemma psl2_exists_three_some_iff {P₁ P₂ P₃ Q₁ Q₂ Q₃ : F}
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃) :
    (∃ g : PSL2 F, pslPerm F g (some P₁) = some Q₁ ∧
        pslPerm F g (some P₂) = some Q₂ ∧ pslPerm F g (some P₃) = some Q₃) ↔
      (Q₁ ≠ Q₂ ∧ Q₁ ≠ Q₃ ∧ Q₂ ≠ Q₃ ∧
        IsSquare (((Q₁ - Q₂) * (Q₂ - Q₃) * (Q₃ - Q₁)) /
          ((P₁ - P₂) * (P₂ - P₃) * (P₃ - P₁)))) := by
  have hP12 : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr h12
  have hP23 : P₂ - P₃ ≠ 0 := sub_ne_zero.mpr h23
  have hP31 : P₃ - P₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have hPprod : (P₁ - P₂) * (P₂ - P₃) * (P₃ - P₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hP12 hP23) hP31
  constructor
  · rintro ⟨g, h1, h2, h3⟩
    have hQ12 : Q₁ ≠ Q₂ := fun h => h12 (Option.some.inj ((pslPerm F g).injective (by rw [h1, h2,
      h])))
    have hQ13 : Q₁ ≠ Q₃ := fun h => h13 (Option.some.inj ((pslPerm F g).injective (by rw [h1, h3,
      h])))
    have hQ23 : Q₂ ≠ Q₃ := fun h => h23 (Option.some.inj ((pslPerm F g).injective (by rw [h2, h3,
      h])))
    refine ⟨hQ12, hQ13, hQ23, ?_⟩
    rcases QuotientGroup.mk_surjective g with ⟨M, rfl⟩
    set a := M.1 0 0; set b := M.1 0 1; set c := M.1 1 0; set d := M.1 1 1
    have hdet : a * d - b * c = 1 := det_sl2 M
    have extract : ∀ x y : F, pslPerm F (QuotientGroup.mk M) (some x) = some y →
        c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = y := by
      intro x y hxy
      rw [pslPerm_mk] at hxy
      change (if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))) = some y at hxy
      by_cases hd0 : c * x + d = 0
      · simp [hd0] at hxy
      · simp only [hd0, ↓reduceIte, Option.some.injEq] at hxy
        exact ⟨hd0, hxy⟩
    rcases extract P₁ Q₁ h1 with ⟨hd1, hq1⟩
    rcases extract P₂ Q₂ h2 with ⟨hd2, hq2⟩
    rcases extract P₃ Q₃ h3 with ⟨hd3, hq3⟩
    have hdiff : ∀ (x y qx qy : F),
        c * x + d ≠ 0 → c * y + d ≠ 0 →
        (a * x + b) / (c * x + d) = qx → (a * y + b) / (c * y + d) = qy →
        qx - qy = (x - y) / ((c * x + d) * (c * y + d)) := by
      intro x y qx qy hx hy hqx hqy
      rw [← hqx, ← hqy, div_sub_div _ _ hx hy]
      congr 1
      linear_combination (x - y) * hdet
    have d12 := hdiff P₁ P₂ Q₁ Q₂ hd1 hd2 hq1 hq2
    have d23 := hdiff P₂ P₃ Q₂ Q₃ hd2 hd3 hq2 hq3
    have d31 := hdiff P₃ P₁ Q₃ Q₁ hd3 hd1 hq3 hq1
    refine ⟨1 / ((c * P₁ + d) * (c * P₂ + d) * (c * P₃ + d)), ?_⟩
    rw [d12, d23, d31]
    field_simp
  · rintro ⟨hQ12, hQ13, hQ23, ⟨s, hs⟩⟩
    have hQ12' : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hQ12
    have hQ23' : Q₂ - Q₃ ≠ 0 := sub_ne_zero.mpr hQ23
    have hQ31' : Q₃ - Q₁ ≠ 0 := sub_ne_zero.mpr hQ13.symm
    have hQprod : (Q₁ - Q₂) * (Q₂ - Q₃) * (Q₃ - Q₁) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hQ12' hQ23') hQ31'
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hs
      exact hQprod ((div_eq_zero_iff.mp hs).resolve_right hPprod)
    -- Construct explicit cross-ratio matrices A(P), A(Q) with det A(X) = (X₁-X₂)(X₂-X₃)(X₃-X₁).
    let aP : Matrix (Fin 2) (Fin 2) F :=
      !![P₃ - P₁, -P₂ * (P₃ - P₁); P₃ - P₂, -P₁ * (P₃ - P₂)]
    let aQadj : Matrix (Fin 2) (Fin 2) F :=
      !![-Q₁ * (Q₃ - Q₂), Q₂ * (Q₃ - Q₁); -(Q₃ - Q₂), Q₃ - Q₁]
    let scale : F := s / ((Q₁ - Q₂) * (Q₂ - Q₃) * (Q₃ - Q₁))
    let mat : Matrix (Fin 2) (Fin 2) F := scale • (aQadj * aP)
    have hdet_mat : mat.det = 1 := by
      have hss : s * s = ((Q₁ - Q₂) * (Q₂ - Q₃) * (Q₃ - Q₁)) /
          ((P₁ - P₂) * (P₂ - P₃) * (P₃ - P₁)) := hs.symm
      have hdetP : aP.det = (P₁ - P₂) * (P₂ - P₃) * (P₃ - P₁) := by
        simp [aP, Matrix.det_fin_two]; ring
      have hdetQadj : aQadj.det = (Q₁ - Q₂) * (Q₂ - Q₃) * (Q₃ - Q₁) := by
        simp [aQadj, Matrix.det_fin_two]; ring
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdetQadj, hdetP]
      simp only [scale]
      rw [div_pow, sq, hss]
      field_simp
    let M : SL2 F := ⟨mat, hdet_mat⟩
    refine ⟨QuotientGroup.mk M, ?_, ?_, ?_⟩
    · -- Check M • some P₁ = some Q₁
      rw [pslPerm_mk]
      simp only [slAct, M, mat, aQadj, aP, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hden : scale * (-(Q₃ - Q₂) * (P₃ - P₁) + (Q₃ - Q₁) * (P₃ - P₂)) * P₁ +
          scale * (-(Q₃ - Q₂) * (-P₂ * (P₃ - P₁)) + (Q₃ - Q₁) * (-P₁ * (P₃ - P₂))) =
          scale * (Q₃ - Q₂) * (P₂ - P₁) * (P₃ - P₁) := by ring
      have hnum : scale * (-Q₁ * (Q₃ - Q₂) * (P₃ - P₁) + Q₂ * (Q₃ - Q₁) * (P₃ - P₂)) * P₁ +
          scale * (-Q₁ * (Q₃ - Q₂) * (-P₂ * (P₃ - P₁)) + Q₂ * (Q₃ - Q₁) * (-P₁ * (P₃ - P₂))) =
          Q₁ * (scale * (Q₃ - Q₂) * (P₂ - P₁) * (P₃ - P₁)) := by ring
      have hsc : scale ≠ 0 := div_ne_zero hs0 hQprod
      have hne : scale * (Q₃ - Q₂) * (P₂ - P₁) * (P₃ - P₁) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hsc (sub_ne_zero.mpr hQ23.symm))
          (sub_ne_zero.mpr h12.symm)) hP31
      simp only [hden, hnum, hne, ↓reduceIte, Option.some.injEq]
      exact mul_div_cancel_right₀ Q₁ hne
    · -- Check M • some P₂ = some Q₂
      rw [pslPerm_mk]
      simp only [slAct, M, mat, aQadj, aP, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hden : scale * (-(Q₃ - Q₂) * (P₃ - P₁) + (Q₃ - Q₁) * (P₃ - P₂)) * P₂ +
          scale * (-(Q₃ - Q₂) * (-P₂ * (P₃ - P₁)) + (Q₃ - Q₁) * (-P₁ * (P₃ - P₂))) =
          scale * (Q₃ - Q₁) * (P₂ - P₁) * (P₃ - P₂) := by ring
      have hnum : scale * (-Q₁ * (Q₃ - Q₂) * (P₃ - P₁) + Q₂ * (Q₃ - Q₁) * (P₃ - P₂)) * P₂ +
          scale * (-Q₁ * (Q₃ - Q₂) * (-P₂ * (P₃ - P₁)) + Q₂ * (Q₃ - Q₁) * (-P₁ * (P₃ - P₂))) =
          Q₂ * (scale * (Q₃ - Q₁) * (P₂ - P₁) * (P₃ - P₂)) := by ring
      have hsc : scale ≠ 0 := div_ne_zero hs0 hQprod
      have hne : scale * (Q₃ - Q₁) * (P₂ - P₁) * (P₃ - P₂) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hsc hQ31')
          (sub_ne_zero.mpr h12.symm)) (sub_ne_zero.mpr h23.symm)
      simp only [hden, hnum, hne, ↓reduceIte, Option.some.injEq]
      exact mul_div_cancel_right₀ Q₂ hne
    · -- Check M • some P₃ = some Q₃
      rw [pslPerm_mk]
      simp only [slAct, M, mat, aQadj, aP, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hden : scale * (-(Q₃ - Q₂) * (P₃ - P₁) + (Q₃ - Q₁) * (P₃ - P₂)) * P₃ +
          scale * (-(Q₃ - Q₂) * (-P₂ * (P₃ - P₁)) + (Q₃ - Q₁) * (-P₁ * (P₃ - P₂))) =
          scale * (Q₂ - Q₁) * (P₃ - P₂) * (P₃ - P₁) := by ring
      have hnum : scale * (-Q₁ * (Q₃ - Q₂) * (P₃ - P₁) + Q₂ * (Q₃ - Q₁) * (P₃ - P₂)) * P₃ +
          scale * (-Q₁ * (Q₃ - Q₂) * (-P₂ * (P₃ - P₁)) + Q₂ * (Q₃ - Q₁) * (-P₁ * (P₃ - P₂))) =
          Q₃ * (scale * (Q₂ - Q₁) * (P₃ - P₂) * (P₃ - P₁)) := by ring
      have hsc : scale ≠ 0 := div_ne_zero hs0 hQprod
      have hne : scale * (Q₂ - Q₁) * (P₃ - P₂) * (P₃ - P₁) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hsc (sub_ne_zero.mpr hQ12.symm))
          (sub_ne_zero.mpr h23.symm)) hP31
      simp only [hden, hnum, hne, ↓reduceIte, Option.some.injEq]
      exact mul_div_cancel_right₀ Q₃ hne

/-- Fixed point count `fix(g) = #{P ∈ PG₁(q) : g • P = P}`. -/
noncomputable def fixCount (g : PSL2 F) : ℕ :=
  (Finset.univ.filter (fun P : PG1 F => pslPerm F g P = P)).card

lemma fixCount_inv (g : PSL2 F) : fixCount g⁻¹ = fixCount g := by
  unfold fixCount
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_inv]
  exact Equiv.symm_apply_eq (pslPerm F g) |>.trans eq_comm

lemma fixCount_mul_comm (g₁ g₂ : PSL2 F) : fixCount (g₁ * g₂) = fixCount (g₂ * g₁) := by
  unfold fixCount
  refine Finset.card_bij (fun P _ => pslPerm F g₂ P) ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, Equiv.Perm.mul_apply] at hP ⊢
    exact congrArg (pslPerm F g₂) hP
  · intro P₁ _ P₂ _ h
    exact (pslPerm F g₂).injective h
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, Equiv.Perm.mul_apply] at hQ ⊢
    refine ⟨pslPerm F g₂⁻¹ Q, ?_, ?_⟩
    · have h1 := congrArg (pslPerm F g₂⁻¹) hQ
      have h1' : pslPerm F g₁ Q = pslPerm F g₂⁻¹ Q := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, ← Equiv.Perm.mul_apply, ← map_mul,
          inv_mul_cancel, one_mul] at h1
        exact h1
      have h2 : pslPerm F g₂ (pslPerm F g₂⁻¹ Q) = Q := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [h2, h1']
    · rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

lemma fixCount_conj (c g : PSL2 F) : fixCount (c * g * c⁻¹) = fixCount g := by
  rw [fixCount_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

end TransitivityAndCard

end Razafimahatratra2612

end
