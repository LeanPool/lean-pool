/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Chebyshev
public import LeanPool.Erdos36LowerBound.Embedding
public import LeanPool.Erdos36LowerBound.Regime1Cert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Regime I Lower Bound (`0 ≤ μ_f ≤ 81/25000`)

Bridges the pure-kernel integer certificate in `Erdos36LowerBound.Regime1Cert` with the
continuous embedding (`Erdos36LowerBound.Embedding`) and Chebyshev / $L^2$-completion /
strict diagonal dominance lemmas (`Erdos36LowerBound.Chebyshev`) to prove
`38058 / 100000 ≤ MaxOverlap A B / N` for every balanced partition with `0 ≤ muF N A ≤ 81/25000`.
-/

@[expose] public section

open MeasureTheory Set BigOperators
open Erdos36.Regime1Data Erdos36.Regime1Cert

namespace Erdos36.Regime1

/-! ### 1. Generic List-to-Finset Bridge Helpers -/

private lemma all_range_true {n : ℕ} {p : ℕ → Bool}
    (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

private lemma natAbs_cast_real (a : Int) : ((Int.natAbs a : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma sumList_eq_finset_sum (xs : List Int) :
    (sumList xs : ℝ) = ∑ i ∈ Finset.range xs.length, ((xs.getD i 0 : Int) : ℝ) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.length_cons, Int.cast_add, Finset.sum_range_succ']
    rw [ih, add_comm]
    rfl

private lemma sumSqList_eq_finset_sum (xs : List Int) :
    (sumSqList xs : ℝ) = ∑ i ∈ Finset.range xs.length, ((xs.getD i 0 : Int) : ℝ) ^ 2 := by
  induction xs with
  | nil => simp [sumSqList]
  | cons x xs ih =>
    simp only [sumSqList, List.length_cons, Int.cast_add, Int.cast_mul, Finset.sum_range_succ']
    rw [ih, add_comm, sq]
    rfl

private lemma dotList_eq_finset_sum {n : ℕ} (xs ys : List Int)
    (hx : xs.length = n) (hy : ys.length = n) :
    (dotList xs ys : ℝ) =
      ∑ i ∈ Finset.range n, ((xs.getD i 0 : Int) : ℝ) * ((ys.getD i 0 : Int) : ℝ) := by
  induction n generalizing xs ys with
  | zero =>
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero hx
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero hy
    subst hx0; subst hy0; simp [dotList]
  | succ m ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        simp only [dotList, Int.cast_add, Int.cast_mul, Finset.sum_range_succ']
        rw [ih xs ys hx hy, add_comm]
        rfl

private lemma frobSqMat_eq_finset_sum {m n : ℕ} (M : List (List Int))
    (hM : M.length = n) (hrows : ∀ i < n, (M.getD i []).length = m) :
    (frobSqMat M : ℝ) =
      ∑ i : Fin n, ∑ j : Fin m, (((M.getD i.val []).getD j.val 0 : Int) : ℝ) ^ 2 := by
  unfold frobSqMat
  rw [sumList_eq_finset_sum, List.length_map, hM, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : (M.map sumSqList).getD i.val 0 = sumSqList (M.getD i.val []) := by
    have hi : i.val < M.length := hM ▸ i.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  rw [hget, sumSqList_eq_finset_sum, hrows i.val i.isLt, ← Fin.sum_univ_eq_sum_range]

private lemma sumList_map_range (n : ℕ) (f : ℕ → Int) :
    (sumList ((List.range n).map f) : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  rw [sumList_eq_finset_sum, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < n := Finset.mem_range.mp hi
  have hget : ((List.range n).map f).getD i 0 = f i := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
  rw [hget]

private lemma dims_unpack :
    qInt.length = 41 ∧ aInt.length = 41 ∧ edgesNum.length = 80 ∧ invPNum.length = 79 ∧
    zwHiTerms.length = 41 ∧ zwLoTerms.length = 41 ∧ iwLoTerms.length = 41 ∧
    intPHiTerms.length = 79 ∧
    momChunk0.length = 81 ∧ momChunk1.length = 81 ∧ momChunk2.length = 81 ∧
    momChunk3.length = 81 ∧ momApprox.length = 81 ∧
    (geTildeRows.length = 41 ∧ ∀ j < 41, (geTildeRows.getD j []).length = 41) ∧
    (goTildeRows.length = 40 ∧ ∀ j < 40, (goTildeRows.getD j []).length = 40) ∧
    (deApprox.length = 40 ∧ ∀ j < 40, (deApprox.getD j []).length = 40) ∧
    (doApprox.length = 40 ∧ ∀ j < 40, (doApprox.getD j []).length = 40) ∧
    (beCols.length = 40 ∧ ∀ j < 40, (beCols.getD j []).length = 41) ∧
    (boCols.length = 40 ∧ ∀ j < 40, (boCols.getD j []).length = 40) ∧
    (reCols.length = 40 ∧ ∀ j < 40, (reCols.getD j []).length = 40) ∧
    (roCols.length = 40 ∧ ∀ j < 40, (roCols.getD j []).length = 40) ∧
    (qeCols.length = 40 ∧ ∀ j < 40, (qeCols.getD j []).length = 41) ∧
    (qoCols.length = 40 ∧ ∀ j < 40, (qoCols.getD j []).length = 40) := by
  have h := h_dims
  unfold checkDims at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩,
    h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, h32⟩, h33⟩
  have rowLen : ∀ (M : List (List Int)) (n m : ℕ), M.length = n →
      (∀ r ∈ M, r.length = m) → ∀ j < n, (M.getD j []).length = m := by
    intro M n m hlen hall j hj
    have hjM : j < M.length := hlen ▸ hj
    have hget : M.getD j [] = M[j] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjM, Option.getD_some]
    rw [hget]
    exact hall M[j] (List.getElem_mem hjM)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    ⟨h14, rowLen _ _ _ h14 h15⟩, ⟨h16, rowLen _ _ _ h16 h17⟩,
    ⟨h18, rowLen _ _ _ h18 h19⟩, ⟨h20, rowLen _ _ _ h20 h21⟩,
    ⟨h22, rowLen _ _ _ h22 h23⟩, ⟨h24, rowLen _ _ _ h24 h25⟩,
    ⟨h26, rowLen _ _ _ h26 h27⟩, ⟨h28, rowLen _ _ _ h28 h29⟩,
    ⟨h30, rowLen _ _ _ h30 h31⟩, ⟨h32, rowLen _ _ _ h32 h33⟩⟩

/-! ### 2. Weight Polynomial, Autocorrelation, and Scalar Integral Bounds -/

/-- The Chebyshev weight coefficient decoded as a real number. -/
noncomputable def qReal (m : ℕ) : ℝ := ((qInt.getD m 0 : Int) : ℝ) / (qDen : ℝ)
/-- The autocorrelation coefficient decoded as a real number. -/
noncomputable def aReal (d : ℕ) : ℝ := ((aInt.getD d 0 : Int) : ℝ) / ((qDen : ℝ) ^ 2)
/-- The polynomial certificate weight for Regime I. -/
noncomputable def wFun (t : ℝ) : ℝ := weightPoly 40 qReal t

private lemma qDen_pos : (0 : ℝ) < (qDen : ℝ) := by unfold qDen; norm_num
private lemma qDenSq_eq : (qDenSq : ℝ) = (qDen : ℝ) ^ 2 := by unfold qDenSq; push_cast; ring

private lemma autocorr_qReal {d : ℕ} (hd : d ≤ 40) : autocorr 40 qReal d = aReal d := by
  have ha := all_range_true h_autocorr (by omega : d < 41)
  simp only [beq_iff_eq] at ha
  have hqlen := dims_unpack.1
  unfold aReal autocorr
  rw [ha]
  unfold autocorrInt
  by_cases hd0 : d = 0
  · subst hd0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [sumSqList_eq_finset_sum, hqlen, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold qReal; rw [div_pow]
  · simp only [beq_iff_eq, hd0, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
    rw [sumList_map_range, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold qReal
    push_cast
    ring

private lemma integral_wFun_eq_sum :
    ∫ t in (-2 : ℝ)..2, wFun t =
      ∑ d ∈ Finset.range 41, aReal d * (4 / (1 - 4 * (d : ℝ) ^ 2)) := by
  unfold wFun weightPoly
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [intervalIntegral.integral_const_mul, integral_chebT_even_half,
      autocorr_qReal (by have := Finset.mem_range.mp hd; omega)]
  · intro d _
    have hc : Continuous (fun t : ℝ => autocorr 40 qReal d * chebT (2 * d) (t / 2)) := by
      have hT := (continuous_chebT (2 * d)).comp (continuous_id.div_const 2)
      fun_prop
    exact hc.intervalIntegrable _ _

private lemma integral_tent_wFun_eq_sum :
    (1 / 4 : ℝ) * ∫ t in (-2 : ℝ)..2, (2 - |t|) * wFun t =
      ∑ d ∈ Finset.range 41, aReal d * chebJ d := by
  unfold wFun weightPoly
  have heq : (fun t : ℝ => (2 - |t|) * ∑ d ∈ Finset.range 41, autocorr 40 qReal d * chebT (2 * d)
    (t / 2)) =
      fun t => ∑ d ∈ Finset.range 41, autocorr 40 qReal d * ((2 - |t|) * chebT (2 * d) (t / 2)) :=
        by
    ext t; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [heq, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [intervalIntegral.integral_const_mul]
    have hJ := integral_tent_chebT_even_half d
    rw [autocorr_qReal (by have := Finset.mem_range.mp hd; omega),
      ← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc, hJ]
  · intro d _
    have hc : Continuous (fun t : ℝ => autocorr 40 qReal d * ((2 - |t|) * chebT (2 * d) (t /
      2))) := by
      have hT := (continuous_chebT (2 * d)).comp (continuous_id.div_const 2)
      fun_prop
    exact hc.intervalIntegrable _ _

private lemma S60_pos : (0 : ℝ) < (S60 : ℝ) := by unfold S60; norm_num

private lemma integral_wFun_bounds :
    (sumList zwLoTerms : ℝ) / (S60 : ℝ) ≤ ∫ t in (-2 : ℝ)..2, wFun t ∧
    ∫ t in (-2 : ℝ)..2, wFun t ≤ (sumList zwHiTerms : ℝ) / (S60 : ℝ) := by
  have hlo_len := dims_unpack.2.2.2.2.2.1
  have hhi_len := dims_unpack.2.2.2.2.1
  rw [integral_wFun_eq_sum, sumList_eq_finset_sum, sumList_eq_finset_sum,
    hlo_len, hhi_len, Finset.sum_div, Finset.sum_div]
  have hterm : ∀ d ∈ Finset.range 41,
      ((zwLoTerms.getD d 0 : Int) : ℝ) / (S60 : ℝ) ≤ aReal d * (4 / (1 - 4 * (d : ℝ) ^ 2)) ∧
      aReal d * (4 / (1 - 4 * (d : ℝ) ^ 2)) ≤ ((zwHiTerms.getD d 0 : Int) : ℝ) / (S60 : ℝ) := by
    intro d hd
    have hchk := all_range_true h_zw_terms (Finset.mem_range.mp hd)
    unfold checkZwTerm at hchk
    have hS := S60_pos
    have hq := qDen_pos
    unfold aReal
    by_cases hd0 : d = 0
    · subst hd0
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have h1 : ((zwLoTerms.getD 0 0 : Int) : ℝ) * (qDen : ℝ) ^ 2 ≤
          4 * ((aInt.getD 0 0 : Int) : ℝ) * (S60 : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hchk.1
        push_cast at this; rw [qDenSq_eq] at this; linarith
      have h2 : 4 * ((aInt.getD 0 0 : Int) : ℝ) * (S60 : ℝ) ≤
          ((zwHiTerms.getD 0 0 : Int) : ℝ) * (qDen : ℝ) ^ 2 := by
        have := (Int.cast_le (R := ℝ)).mpr hchk.2
        push_cast at this; rw [qDenSq_eq] at this; linarith
      have hval : ((aInt.getD 0 0 : Int) : ℝ) / (qDen : ℝ) ^ 2 * (4 / (1 - 4 * ((0 : ℕ) : ℝ) ^ 2)) =
          4 * ((aInt.getD 0 0 : Int) : ℝ) / (qDen : ℝ) ^ 2 := by norm_num; ring
      rw [hval]
      constructor
      · rw [div_le_div_iff₀ hS (sq_pos_of_pos hq)]; linarith
      · rw [div_le_div_iff₀ (sq_pos_of_pos hq) hS]; linarith
    · simp only [beq_iff_eq, hd0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      have hden_pos : (0 : ℝ) < (qDen : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 - 1) := by
        have : (0 : ℝ) < 4 * (d : ℝ) ^ 2 - 1 := by nlinarith
        exact mul_pos (sq_pos_of_pos hq) this
      have h1 : ((zwLoTerms.getD d 0 : Int) : ℝ) * ((qDen : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 - 1)) ≤
          (-4 * ((aInt.getD d 0 : Int) : ℝ)) * (S60 : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hchk.1
        push_cast at this; rw [qDenSq_eq] at this; nlinarith
      have h2 : (-4 * ((aInt.getD d 0 : Int) : ℝ)) * (S60 : ℝ) ≤
          ((zwHiTerms.getD d 0 : Int) : ℝ) * ((qDen : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 - 1)) := by
        have := (Int.cast_le (R := ℝ)).mpr hchk.2
        push_cast at this; rw [qDenSq_eq] at this; nlinarith
      have hval : ((aInt.getD d 0 : Int) : ℝ) / (qDen : ℝ) ^ 2 * (4 / (1 - 4 * (d : ℝ) ^ 2)) =
          (-4 * ((aInt.getD d 0 : Int) : ℝ)) / ((qDen : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 - 1)) := by
        have hne1 : 1 - 4 * (d : ℝ) ^ 2 ≠ 0 := by nlinarith
        have hne2 : 4 * (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        have hqne : (qDen : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hq).ne'
        field_simp; ring
      rw [hval]
      constructor
      · rw [div_le_div_iff₀ hS hden_pos]; linarith
      · rw [div_le_div_iff₀ hden_pos hS]; linarith
  exact ⟨Finset.sum_le_sum fun d hd => (hterm d hd).1,
         Finset.sum_le_sum fun d hd => (hterm d hd).2⟩

private lemma integral_tent_wFun_ge :
    (sumList iwLoTerms : ℝ) / (S60 : ℝ) ≤ (1 / 4 : ℝ) * ∫ t in (-2 : ℝ)..2, (2 - |t|) * wFun t := by
  have hiw_len := dims_unpack.2.2.2.2.2.2.1
  rw [integral_tent_wFun_eq_sum, sumList_eq_finset_sum, hiw_len, Finset.sum_div]
  refine Finset.sum_le_sum fun d hd => ?_
  have hchk := all_range_true h_iw_terms (Finset.mem_range.mp hd)
  unfold checkIwTerm at hchk
  have hS := S60_pos
  have hq := qDen_pos
  unfold aReal
  match d with
  | 0 =>
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have h1 : ((iwLoTerms.getD 0 0 : Int) : ℝ) * (qDen : ℝ) ^ 2 ≤
        ((aInt.getD 0 0 : Int) : ℝ) * (S60 : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hchk
      push_cast at this; rw [qDenSq_eq] at this; linarith
    simp only [chebJ, mul_one]
    rw [div_le_div_iff₀ hS (sq_pos_of_pos hq)]; linarith
  | 1 =>
    simp only [show (1 == 0) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hchk
    have h1 : ((iwLoTerms.getD 1 0 : Int) : ℝ) * (3 * (qDen : ℝ) ^ 2) ≤
        (-2 * ((aInt.getD 1 0 : Int) : ℝ)) * (S60 : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hchk
      push_cast at this; rw [qDenSq_eq] at this; linarith
    simp only [chebJ]
    have hval : ((aInt.getD 1 0 : Int) : ℝ) / (qDen : ℝ) ^ 2 * (-2 / 3) =
        (-2 * ((aInt.getD 1 0 : Int) : ℝ)) / (3 * (qDen : ℝ) ^ 2) := by ring
    rw [hval, div_le_div_iff₀ hS (by positivity : (0 : ℝ) < 3 * (qDen : ℝ) ^ 2)]
    linarith
  | m + 2 =>
    have hne0 : (m + 2 == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
    simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
    have hp1_pos : (0 : ℝ) < 4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hp2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hden_pos : (0 : ℝ) < (qDen : ℝ) ^ 2 * (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1) *
        (((m + 2 : ℕ) : ℝ) ^ 2 - 1) := by positivity
    have h1 := (Int.cast_le (R := ℝ)).mpr hchk
    have hcheb : chebJ (m + 2) =
        (if (m + 2) % 2 = 0
         then -2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1) + (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1)
         else -2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) /
        ((4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
      unfold chebJ
      have hneA : 1 - 4 * ((m + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by nlinarith
      have hneB : 4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have hneC : ((m + 2 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      by_cases hev : (m + 2) % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ (m + 2) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
        rw [hpow]; field_simp; ring
      · simp only [hev, ↓reduceIte]
        have hpow : (-1 : ℝ) ^ (m + 2) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [hpow]; field_simp; ring
    rw [hcheb]
    have hval : ((aInt.getD (m + 2) 0 : Int) : ℝ) / (qDen : ℝ) ^ 2 *
        ((if (m + 2) % 2 = 0
          then -2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1) + (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1)
          else -2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) /
         ((4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))) =
        (((aInt.getD (m + 2) 0 : Int) : ℝ) *
          (if (m + 2) % 2 = 0
           then -2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1) + (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1)
           else -2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1))) /
        ((qDen : ℝ) ^ 2 * (4 * ((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (((m + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
      rw [div_mul_div_comm, mul_assoc]
    rw [hval, div_le_div_iff₀ hS hden_pos]
    by_cases hev : (m + 2) % 2 = 0
    · simp only [beq_iff_eq, hev, ↓reduceIte] at h1 ⊢
      push_cast at h1 ⊢; rw [qDenSq_eq] at h1; ring_nf at h1 ⊢; linarith
    · have hbeq : ((m + 2) % 2 == 0) = false := beq_false_of_ne hev
      simp only [hbeq, Bool.false_eq_true, hev, ↓reduceIte] at h1 ⊢
      push_cast at h1 ⊢; rw [qDenSq_eq] at h1; ring_nf at h1 ⊢; linarith

/-! ### 3. Piecewise-Constant Even Weight `pFun` / `invPFun` on `[-1, 1]` -/

/-- The endpoint of a bin of the piecewise-constant certificate weight. -/
noncomputable def binEdge (k : ℕ) : ℝ := (edgesNum.getD k 0 : ℝ) / 256
/-- The positive reciprocal weight assigned to a bin. -/
noncomputable def binInvP (b : ℕ) : ℝ := (invPNum.getD b 0 : ℝ) / (invPDen : ℝ)

/-- The piecewise-constant reciprocal weight on the symmetric interval. -/
noncomputable def invPFun (x : ℝ) : ℝ :=
  if x = 0 then binInvP 0
  else ∑ b ∈ Finset.range 79,
    Set.indicator (Set.Ioc (binEdge b) (binEdge (b + 1))) (fun _ => binInvP b) |x|

/-- The weight used in the two weighted square completions. -/
noncomputable def pFun (x : ℝ) : ℝ := (invPFun x)⁻¹

private lemma edges_props :
    edgesNum.getD 0 0 = 0 ∧ edgesNum.getD 79 0 = 256 ∧
    (∀ b < 79, edgesNum.getD b 0 < edgesNum.getD (b + 1) 0) ∧
    (∀ b < 79, 0 < invPNum.getD b 0) := by
  have h := h_edges
  unfold checkEdges at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨h0, h79⟩, hmono⟩, hpos⟩
  have he0 : edgesNum.getD 0 0 = 0 := by
    have hlen : 0 < edgesNum.length := by rw [dims_unpack.2.2.1]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at h0 ⊢
    exact h0
  refine ⟨he0, h79, fun b hb => hmono b (List.mem_range.mpr hb), fun b hb => ?_⟩
  have hlen : b < invPNum.length := by rw [dims_unpack.2.2.2.1]; exact hb
  have hget : invPNum.getD b 0 = invPNum[b] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  rw [hget]
  exact hpos invPNum[b] (List.getElem_mem hlen)

private lemma binEdge_zero : binEdge 0 = 0 := by
  unfold binEdge; rw [edges_props.1]; simp

private lemma binEdge_79 : binEdge 79 = 1 := by
  unfold binEdge; rw [edges_props.2.1]; norm_num

private lemma binEdge_strictMono {a b : ℕ} (hab : a < b) (hb : b ≤ 79) :
    binEdge a < binEdge b := by
  induction b with
  | zero => omega
  | succ k ih =>
    have hstep : binEdge k < binEdge (k + 1) := by
      unfold binEdge
      have := edges_props.2.2.1 k (by omega)
      have hcast : (edgesNum.getD k 0 : ℝ) < (edgesNum.getD (k + 1) 0 : ℝ) := by exact_mod_cast this
      linarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | heq
    · exact (ih hlt (by omega)).trans hstep
    · subst heq; exact hstep

private lemma binEdge_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 79) :
    binEdge a ≤ binEdge b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (binEdge_strictMono hlt hb).le

private lemma binInvP_pos {b : ℕ} (hb : b < 79) : 0 < binInvP b := by
  unfold binInvP invPDen
  have h1 : (0 : ℝ) < (invPNum.getD b 0 : ℝ) := by exact_mod_cast edges_props.2.2.2 b hb
  positivity

private lemma invPFun_neg (x : ℝ) : invPFun (-x) = invPFun x := by
  unfold invPFun
  simp only [neg_eq_zero, abs_neg]

private lemma pFun_neg (x : ℝ) : pFun (-x) = pFun x := by
  unfold pFun; rw [invPFun_neg]

private lemma invPFun_eq_binInvP_on_bin {b : ℕ} (hb : b < 79) {x : ℝ}
    (hx : x ∈ Set.Ioc (binEdge b) (binEdge (b + 1))) :
    invPFun x = binInvP b := by
  have hx0 : 0 < x := lt_of_le_of_lt (binEdge_zero ▸ binEdge_mono (Nat.zero_le b) (by omega)) hx.1
  unfold invPFun
  simp only [hx0.ne', ↓reduceIte, abs_of_pos hx0]
  rw [Finset.sum_eq_single b]
  · simp [Set.indicator_of_mem hx]
  · intro c hc hcb
    have hc79 : c < 79 := Finset.mem_range.mp hc
    apply Set.indicator_of_notMem
    intro hxc
    rcases lt_or_gt_of_ne hcb with hlt | hgt
    · have := binEdge_mono (Nat.succ_le_of_lt hlt) (by omega)
      linarith [hx.1, hxc.2]
    · have := binEdge_mono (Nat.succ_le_of_lt hgt) (by omega)
      linarith [hx.2, hxc.1]
  · intro hnot; exact absurd (Finset.mem_range.mpr hb) hnot

private lemma pFun_eq_inv_binInvP_on_bin {b : ℕ} (hb : b < 79) {x : ℝ}
    (hx : x ∈ Set.Ioc (binEdge b) (binEdge (b + 1))) :
    pFun x = (binInvP b)⁻¹ := by
  unfold pFun; rw [invPFun_eq_binInvP_on_bin hb hx]

private lemma exists_bin_of_Ioc {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ b < 79, y ∈ Set.Ioc (binEdge b) (binEdge (b + 1)) := by
  suffices ∀ k ≤ 79, 0 < y → y ≤ binEdge k → ∃ b < k, y ∈ Set.Ioc (binEdge b) (binEdge (b + 1)) by
    exact this 79 le_rfl hy.1 (binEdge_79 ▸ hy.2)
  intro k hk hy0 hyk
  induction k with
  | zero => rw [binEdge_zero] at hyk; linarith
  | succ m ih =>
    by_cases hm : y ≤ binEdge m
    · obtain ⟨b, hb, hmem⟩ := ih (by omega) hm
      exact ⟨b, by omega, hmem⟩
    · exact ⟨m, Nat.lt_succ_self m, ⟨lt_of_not_ge hm, hyk⟩⟩

private lemma invPFun_pos {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < invPFun x := by
  by_cases hx0 : x = 0
  · subst hx0; unfold invPFun; simp [binInvP_pos (by omega : 0 < 79)]
  · have habs : |x| ∈ Set.Ioc (0 : ℝ) 1 := ⟨abs_pos.mpr hx0, abs_le.mpr ⟨hx.1, hx.2⟩⟩
    obtain ⟨b, hb, hmem⟩ := exists_bin_of_Ioc habs
    have h1 : invPFun |x| = binInvP b := invPFun_eq_binInvP_on_bin hb hmem
    have h2 : invPFun x = invPFun |x| := by
      rcases le_or_gt 0 x with hnn | hneg
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg, invPFun_neg]
    rw [h2, h1]; exact binInvP_pos hb

private lemma pFun_pos {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : 0 < pFun x :=
  inv_pos.mpr (invPFun_pos hx)

private lemma pFun_mul_invPFun {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    pFun x * invPFun x = 1 :=
  inv_mul_cancel₀ (invPFun_pos hx).ne'

private lemma measurable_invPFun : Measurable invPFun := by
  unfold invPFun
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  refine Finset.measurable_sum _ fun b _ => ?_
  exact (measurable_const.indicator measurableSet_Ioc).comp continuous_abs.measurable

private lemma measurable_pFun : Measurable pFun :=
  measurable_invPFun.inv

private lemma pFun_le_sum {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    pFun x ≤ ∑ b ∈ Finset.range 79, (binInvP b)⁻¹ := by
  have hnn : ∀ b ∈ Finset.range 79, 0 ≤ (binInvP b)⁻¹ := fun b hb =>
    (inv_pos.mpr (binInvP_pos (Finset.mem_range.mp hb))).le
  by_cases hx0 : x = 0
  · subst hx0
    have : pFun 0 = (binInvP 0)⁻¹ := by unfold pFun invPFun; simp
    rw [this]
    exact Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega))
  · have habs : |x| ∈ Set.Ioc (0 : ℝ) 1 := ⟨abs_pos.mpr hx0, abs_le.mpr ⟨hx.1, hx.2⟩⟩
    obtain ⟨b, hb, hmem⟩ := exists_bin_of_Ioc habs
    have h2 : pFun x = pFun |x| := by
      rcases le_or_gt 0 x with hnn' | hneg
      · rw [abs_of_nonneg hnn']
      · rw [abs_of_neg hneg, pFun_neg]
    rw [h2, pFun_eq_inv_binInvP_on_bin hb hmem]
    exact Finset.single_le_sum hnn (Finset.mem_range.mpr hb)

private lemma invPFun_le_sum {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    invPFun x ≤ ∑ b ∈ Finset.range 79, binInvP b := by
  have hnn : ∀ b ∈ Finset.range 79, 0 ≤ binInvP b := fun b hb =>
    (binInvP_pos (Finset.mem_range.mp hb)).le
  by_cases hx0 : x = 0
  · subst hx0
    have : invPFun 0 = binInvP 0 := by unfold invPFun; simp
    rw [this]
    exact Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega))
  · have habs : |x| ∈ Set.Ioc (0 : ℝ) 1 := ⟨abs_pos.mpr hx0, abs_le.mpr ⟨hx.1, hx.2⟩⟩
    obtain ⟨b, hb, hmem⟩ := exists_bin_of_Ioc habs
    have h2 : invPFun x = invPFun |x| := by
      rcases le_or_gt 0 x with hnn' | hneg
      · rw [abs_of_nonneg hnn']
      · rw [abs_of_neg hneg, invPFun_neg]
    rw [h2, invPFun_eq_binInvP_on_bin hb hmem]
    exact Finset.single_le_sum hnn (Finset.mem_range.mpr hb)

private lemma intervalIntegrable_bounded_on_Icc {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : Measurable f) (hbnd : ∀ x ∈ Set.Icc a b, |f x| ≤ C) :
    IntervalIntegrable f volume a b := by
  have hconst : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  refine hconst.mono_fun hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab] at hx
  have hmem : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hbnd x hmem).trans (le_abs_self C)

private lemma integral_invPFun_mul_zero_one (φ : ℝ → ℝ) (hφ : Continuous φ) :
    IntervalIntegrable (fun x => invPFun x * φ x) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, invPFun x * φ x =
      ∑ b ∈ Finset.range 79, binInvP b * ∫ x in (binEdge b)..(binEdge (b + 1)), φ x := by
  suffices ∀ k ≤ 79,
      IntervalIntegrable (fun x => invPFun x * φ x) volume (binEdge 0) (binEdge k) ∧
      ∫ x in (binEdge 0)..(binEdge k), invPFun x * φ x =
        ∑ b ∈ Finset.range k, binInvP b * ∫ x in (binEdge b)..(binEdge (b + 1)), φ x by
    simpa only [binEdge_zero, binEdge_79] using this 79 le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨hint_prev, heq_prev⟩ := ih (by omega)
    have hle : binEdge m ≤ binEdge (m + 1) := binEdge_mono (Nat.le_succ m) hk
    have hcongr : ∀ x ∈ Set.uIoc (binEdge m) (binEdge (m + 1)),
        invPFun x * φ x = binInvP m * φ x := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      rw [invPFun_eq_binInvP_on_bin (by omega) hx]
    have hint_step : IntervalIntegrable (fun x => invPFun x * φ x) volume (binEdge m) (binEdge (m +
      1)) := by
      have hc : IntervalIntegrable (fun x => binInvP m * φ x) volume (binEdge m) (binEdge (m +
        1)) :=
        (continuous_const.mul hφ).intervalIntegrable _ _
      exact hc.congr fun x hx => (hcongr x hx).symm
    have heq_step : ∫ x in (binEdge m)..(binEdge (m + 1)), invPFun x * φ x =
        binInvP m * ∫ x in (binEdge m)..(binEdge (m + 1)), φ x := by
      rw [intervalIntegral.integral_of_le hle,
        setIntegral_congr_fun measurableSet_Ioc (fun x hx => hcongr x (by rwa [Set.uIoc_of_le
          hle])),
        ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul]
    refine ⟨hint_prev.trans hint_step, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step,
      heq_prev, heq_step, Finset.sum_range_succ]

private lemma intervalIntegrable_invPFun_mul (φ : ℝ → ℝ) (hφ : Continuous φ) :
    IntervalIntegrable (fun x => invPFun x * φ x) volume (-1) 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine intervalIntegrable_bounded_on_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    (measurable_invPFun.mul hφ.measurable) (C := (∑ b ∈ Finset.range 79, binInvP b) * max M 0) ?_
  intro x hx
  rw [abs_mul, abs_of_pos (invPFun_pos hx)]
  have h1 := invPFun_le_sum hx
  have h2 : |φ x| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
  exact mul_le_mul h1 h2 (abs_nonneg _) (Finset.sum_nonneg fun b hb =>
    (binInvP_pos (Finset.mem_range.mp hb)).le)

private lemma integral_invPFun_mul_even (φ : ℝ → ℝ) (hφ : Continuous φ) (heven : ∀ x, φ (-x) = φ x)
  :
    ∫ x in (-1 : ℝ)..1, invPFun x * φ x =
      2 * ∑ b ∈ Finset.range 79, binInvP b * ∫ x in (binEdge b)..(binEdge (b + 1)), φ x := by
  have hint := intervalIntegrable_invPFun_mul φ hφ
  have h1 : IntervalIntegrable (fun x => invPFun x * φ x) volume (-1) 0 :=
    hint.mono_set (Set.uIcc_subset_uIcc (by simp) (by simp))
  have h2 : IntervalIntegrable (fun x => invPFun x * φ x) volume 0 1 :=
    (integral_invPFun_mul_zero_one φ hφ).1
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ x in (-1 : ℝ)..0, invPFun x * φ x = ∫ x in (0 : ℝ)..1, invPFun x * φ x := by
    have hc := intervalIntegral.integral_comp_neg (f := fun x => invPFun x * φ x) (a := (0 : ℝ))
      (b := 1)
    simp only [neg_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ => by rw [invPFun_neg, heven]
  rw [hneg, (integral_invPFun_mul_zero_one φ hφ).2]
  ring

private lemma integral_pFun_eq :
    ∫ x in (-1 : ℝ)..1, pFun x =
      2 * ∑ b ∈ Finset.range 79, (binEdge (b + 1) - binEdge b) * (binInvP b)⁻¹ := by
  have h01 : IntervalIntegrable pFun volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, pFun x =
        ∑ b ∈ Finset.range 79, (binEdge (b + 1) - binEdge b) * (binInvP b)⁻¹ := by
    suffices ∀ k ≤ 79,
        IntervalIntegrable pFun volume (binEdge 0) (binEdge k) ∧
        ∫ x in (binEdge 0)..(binEdge k), pFun x =
          ∑ b ∈ Finset.range k, (binEdge (b + 1) - binEdge b) * (binInvP b)⁻¹ by
      simpa only [binEdge_zero, binEdge_79] using this 79 le_rfl
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      obtain ⟨hp, he⟩ := ih (by omega)
      have hle : binEdge m ≤ binEdge (m + 1) := binEdge_mono (Nat.le_succ m) hk
      have hcongr : ∀ x ∈ Set.uIoc (binEdge m) (binEdge (m + 1)), pFun x = (binInvP m)⁻¹ := by
        intro x hx; rw [Set.uIoc_of_le hle] at hx; exact pFun_eq_inv_binInvP_on_bin (by omega) hx
      have hstep : IntervalIntegrable pFun volume (binEdge m) (binEdge (m + 1)) :=
        intervalIntegrable_const.congr fun x hx => (hcongr x hx).symm
      have hval : ∫ x in (binEdge m)..(binEdge (m + 1)), pFun x =
          (binEdge (m + 1) - binEdge m) * (binInvP m)⁻¹ := by
        rw [intervalIntegral.integral_of_le hle,
          setIntegral_congr_fun measurableSet_Ioc (fun x hx => hcongr x (by rwa [Set.uIoc_of_le
            hle])),
          ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
      refine ⟨hp.trans hstep, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hp hstep, he, hval,
        Finset.sum_range_succ]
  have hint : IntervalIntegrable pFun volume (-1) 1 :=
    intervalIntegrable_bounded_on_Icc (by norm_num : (-1 : ℝ) ≤ 1) measurable_pFun
      (C := ∑ b ∈ Finset.range 79, (binInvP b)⁻¹) fun x hx => by
        rw [abs_of_pos (pFun_pos hx)]; exact pFun_le_sum hx
  have h1 : IntervalIntegrable pFun volume (-1) 0 :=
    hint.mono_set (Set.uIcc_subset_uIcc (by simp) (by simp))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h01.1]
  have hneg : ∫ x in (-1 : ℝ)..0, pFun x = ∫ x in (0 : ℝ)..1, pFun x := by
    have hc := intervalIntegral.integral_comp_neg (f := pFun) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun x _ => pFun_neg x
  rw [hneg, h01.2]; ring

private lemma integral_pFun_le :
    ∫ x in (-1 : ℝ)..1, pFun x ≤ (sumList intPHiTerms : ℝ) / (S60 : ℝ) := by
  have hlen := dims_unpack.2.2.2.2.2.2.2.1
  rw [integral_pFun_eq, sumList_eq_finset_sum, hlen, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb79 : b < 79 := Finset.mem_range.mp hb
  have hchk : checkIntPTerm b = true := by
    by_cases h40 : b < 40
    · exact all_range_true h_intP_terms_0 h40
    · have := all_range_true h_intP_terms_1 (by omega : b - 40 < 39)
      rwa [show 40 + (b - 40) = b by omega] at this
  unfold checkIntPTerm at hchk
  simp only [decide_eq_true_eq] at hchk
  have hS := S60_pos
  have hnb_pos : (0 : ℝ) < (invPNum.getD b 0 : ℝ) := by exact_mod_cast edges_props.2.2.2 b hb79
  have hnb_eq : invPNum.getD b 1 = invPNum.getD b 0 := by
    have hlt : b < invPNum.length := dims_unpack.2.2.2.1 ▸ hb79
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hnb_eq] at hchk
  have hcast := (Int.cast_le (R := ℝ)).mpr hchk
  push_cast at hcast
  have hden_pos : (0 : ℝ) < 256 * (invPNum.getD b 0 : ℝ) := by positivity
  unfold binEdge binInvP
  have hval : 2 * (((edgesNum.getD (b + 1) 0 : ℝ) / 256 - (edgesNum.getD b 0 : ℝ) / 256) *
      ((invPNum.getD b 0 : ℝ) / (invPDen : ℝ))⁻¹) =
      2 * ((edgesNum.getD (b + 1) 0 : ℝ) - (edgesNum.getD b 0 : ℝ)) * (invPDen : ℝ) /
      (256 * (invPNum.getD b 0 : ℝ)) := by
    have hne1 : (invPNum.getD b 0 : ℝ) ≠ 0 := hnb_pos.ne'
    have hne2 : (invPDen : ℝ) ≠ 0 := by unfold invPDen; norm_num
    field_simp
  rw [hval, div_le_div_iff₀ hden_pos hS]
  linarith

/-! ### 4. 4-Chunk Exact Integer Chebyshev Moments & Gram Matrix Approximation -/

/-- The exact weighted integral of a Chebyshev basis polynomial. -/
noncomputable def exactMoment (r : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * r) x

private lemma chebAntideriv_even_zero (r : ℕ) : chebAntideriv (2 * r) 0 = 0 := by
  cases r with
  | zero => simp [chebAntideriv]
  | succ m =>
    have heq : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [heq, chebAntideriv]
    have h1 : chebT (2 * m + 3) 0 = 0 := chebT_zero_odd (m + 1)
    have h2 : chebT (2 * m + 1) 0 = 0 := chebT_zero_odd m
    rw [h1, h2]; ring

private lemma exactMoment_abel (r : ℕ) :
    exactMoment r =
      2 * binInvP 78 * chebAntideriv (2 * r) 1 +
      ∑ k ∈ Finset.range 78,
        2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k + 1)) := by
  unfold exactMoment
  rw [integral_invPFun_mul_even (chebT (2 * r)) (continuous_chebT _) (chebT_even_neg r)]
  have hterm : ∀ b ∈ Finset.range 79,
      binInvP b * ∫ x in (binEdge b)..(binEdge (b + 1)), chebT (2 * r) x =
      binInvP b * chebAntideriv (2 * r) (binEdge (b + 1)) -
      binInvP b * chebAntideriv (2 * r) (binEdge b) := by
    intro b _; rw [integral_chebT]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hs1 : ∑ x ∈ Finset.range 79, binInvP x * chebAntideriv (2 * r) (binEdge (x + 1)) =
      (∑ x ∈ Finset.range 78, binInvP x * chebAntideriv (2 * r) (binEdge (x + 1))) +
      binInvP 78 * chebAntideriv (2 * r) 1 := by
    rw [Finset.sum_range_succ, binEdge_79]
  have hs2 : ∑ x ∈ Finset.range 79, binInvP x * chebAntideriv (2 * r) (binEdge x) =
      ∑ x ∈ Finset.range 78, binInvP (x + 1) * chebAntideriv (2 * r) (binEdge (x + 1)) := by
    rw [Finset.sum_range_succ', binEdge_zero, chebAntideriv_even_zero, mul_zero, add_zero]
  rw [hs1, hs2]
  rw [show (∑ x ∈ Finset.range 78, binInvP x * chebAntideriv (2 * r) (binEdge (x + 1))) +
        binInvP 78 * chebAntideriv (2 * r) 1 -
        ∑ x ∈ Finset.range 78, binInvP (x + 1) * chebAntideriv (2 * r) (binEdge (x + 1)) =
      binInvP 78 * chebAntideriv (2 * r) 1 +
      ∑ x ∈ Finset.range 78, (binInvP x - binInvP (x + 1)) * chebAntideriv (2 * r) (binEdge (x +
        1)) by
    rw [show (∑ x ∈ Finset.range 78, binInvP x * chebAntideriv (2 * r) (binEdge (x + 1))) +
          binInvP 78 * chebAntideriv (2 * r) 1 -
          ∑ x ∈ Finset.range 78, binInvP (x + 1) * chebAntideriv (2 * r) (binEdge (x + 1)) =
        binInvP 78 * chebAntideriv (2 * r) 1 +
          ((∑ x ∈ Finset.range 78, binInvP x * chebAntideriv (2 * r) (binEdge (x + 1))) -
           ∑ x ∈ Finset.range 78, binInvP (x + 1) * chebAntideriv (2 * r) (binEdge (x + 1))) by
             ring,
      ← Finset.sum_sub_distrib]
    have : ∀ x ∈ Finset.range 78,
        binInvP x * chebAntideriv (2 * r) (binEdge (x + 1)) -
        binInvP (x + 1) * chebAntideriv (2 * r) (binEdge (x + 1)) =
        (binInvP x - binInvP (x + 1)) * chebAntideriv (2 * r) (binEdge (x + 1)) := fun _ _ => by
          ring
    rw [Finset.sum_congr rfl this]]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

private lemma chebT_scaled_step (e : Int) (m : ℕ) (sp sc : Int)
    (hsp : (sp : ℝ) = (256 : ℝ) ^ m * chebT m ((e : ℝ) / 256))
    (hsc : (sc : ℝ) = (256 : ℝ) ^ (m + 1) * chebT (m + 1) ((e : ℝ) / 256)) :
    ((2 * e * sc - 65536 * sp : Int) : ℝ) =
      (256 : ℝ) ^ (m + 2) * chebT (m + 2) ((e : ℝ) / 256) := by
  push_cast
  rw [hsp, hsc, chebT]
  ring

private lemma checkChunkLoop_sound (approx : List Int) (pairs : List (Int × Int)) :
    ∀ (rem r : ℕ) (pow256 : Int) (st : List (Int × Int × Int × Int)),
      1 ≤ r →
      (pow256 : ℝ) = (256 : ℝ) ^ (2 * r - 1) →
      st.length = pairs.length →
      (∀ i < pairs.length,
        let p := pairs.getD i (0, 0)
        let s := st.getD i (0, 0, 0, 0)
        s.1 = p.1 ∧ s.2.1 = p.2 ∧
        (s.2.2.1 : ℝ) = (256 : ℝ) ^ (2 * r - 2) * chebT (2 * r - 2) ((p.1 : ℝ) / 256) ∧
        (s.2.2.2 : ℝ) = (256 : ℝ) ^ (2 * r - 1) * chebT (2 * r - 1) ((p.1 : ℝ) / 256)) →
      checkChunkLoop approx rem r pow256 st = true →
      ∀ t < rem,
        |(∑ i ∈ Finset.range pairs.length,
            2 * (((pairs.getD i (0, 0)).2 : ℝ) / 1000) *
              chebAntideriv (2 * (r + t)) (((pairs.getD i (0, 0)).1 : ℝ) / 256)) -
         ((approx.getD (r + t) 0 : Int) : ℝ) / (S56 : ℝ)| ≤ 1 / (S56 : ℝ) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ t ht; omega
  | succ rem' ih =>
    intro r pow256 st hr hpow hlen hinv hchk t ht
    unfold checkChunkLoop at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hok, hnext⟩
    set st2r := st.map fun (e, w, sp, sc) => (e, w, sc, 2 * e * sc - 65536 * sp)
    set st2rp1 := st2r.map fun (e, w, sp, sc) => (e, w, sc, 2 * e * sc - 65536 * sp)
    have hinv2 : ∀ i < pairs.length,
        let p := pairs.getD i (0, 0)
        let s := st2rp1.getD i (0, 0, 0, 0)
        s.1 = p.1 ∧ s.2.1 = p.2 ∧
        (s.2.2.1 : ℝ) = (256 : ℝ) ^ (2 * r) * chebT (2 * r) ((p.1 : ℝ) / 256) ∧
        (s.2.2.2 : ℝ) = (256 : ℝ) ^ (2 * r + 1) * chebT (2 * r + 1) ((p.1 : ℝ) / 256) := by
      intro i hi
      have hist : i < st.length := hlen ▸ hi
      have hst2r_len : st2r.length = st.length := List.length_map _
      have hi2r : i < st2r.length := hst2r_len ▸ hist
      have hget1 : st2r.getD i (0, 0, 0, 0) =
          let (e, w, sp, sc) := st.getD i (0, 0, 0, 0); (e, w, sc, 2 * e * sc - 65536 * sp) := by
        simp only [st2r, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hist, Option.map_some, Option.getD_some]
      have hget2 : st2rp1.getD i (0, 0, 0, 0) =
          let (e, w, sp, sc) := st2r.getD i (0, 0, 0, 0); (e, w, sc, 2 * e * sc - 65536 * sp) := by
        simp only [st2rp1, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi2r, Option.map_some, Option.getD_some]
      obtain ⟨h1, h2, h3, h4⟩ := hinv i hi
      rw [hget2, hget1]
      dsimp only
      refine ⟨h1, h2, ?_, ?_⟩
      · have hstep1 := chebT_scaled_step (st.getD i (0, 0, 0, 0)).1 (2 * r - 2)
          (st.getD i (0, 0, 0, 0)).2.2.1 (st.getD i (0, 0, 0, 0)).2.2.2
          (by rwa [h1]) (by rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega]; rwa [h1])
        rw [show 2 * r - 2 + 2 = 2 * r by omega, h1] at hstep1
        rw [h1]; exact hstep1
      · have hstep1 := chebT_scaled_step (st.getD i (0, 0, 0, 0)).1 (2 * r - 2)
          (st.getD i (0, 0, 0, 0)).2.2.1 (st.getD i (0, 0, 0, 0)).2.2.2
          (by rwa [h1]) (by rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega]; rwa [h1])
        rw [show 2 * r - 2 + 2 = 2 * r by omega] at hstep1
        have hstep2 := chebT_scaled_step (st.getD i (0, 0, 0, 0)).1 (2 * r - 1)
          (st.getD i (0, 0, 0, 0)).2.2.2
          (2 * (st.getD i (0, 0, 0, 0)).1 * (st.getD i (0, 0, 0, 0)).2.2.2 -
            65536 * (st.getD i (0, 0, 0, 0)).2.2.1)
          (by rwa [h1]) (by rw [show 2 * r - 1 + 1 = 2 * r by omega]; exact hstep1)
        rw [show 2 * r - 1 + 2 = 2 * r + 1 by omega, h1] at hstep2
        rw [h1]; exact hstep2
    cases t with
    | zero =>
      simp only [Nat.add_zero]
      have hpowNext : (pow256 : ℝ) * 65536 = (256 : ℝ) ^ (2 * r + 1) := by
        rw [hpow, show 2 * r + 1 = (2 * r - 1) + 2 by omega, pow_add]; ring
      have hden_pos : (0 : ℝ) < ((1000 * (2 * (r : Int) + 1) * (2 * (r : Int) - 1) * (pow256 *
        65536) : Int) : ℝ) := by
        push_cast; rw [hpowNext]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have h1 : (0 : ℝ) < 2 * (r : ℝ) - 1 := by linarith
        positivity
      have hS56 : (0 : ℝ) < (S56 : ℝ) := by unfold S56; norm_num
      have hnum_eq :
          (sumList ((st.zip st2rp1).map fun ((_, w, _, s2rm1), (_, _, _, s2rp1)) =>
            w * ((2 * (r : Int) - 1) * s2rp1 - (2 * (r : Int) + 1) * 65536 * s2rm1)) : ℝ) /
          ((1000 * (2 * (r : Int) + 1) * (2 * (r : Int) - 1) * (pow256 * 65536) : Int) : ℝ) =
          ∑ i ∈ Finset.range pairs.length,
            2 * (((pairs.getD i (0, 0)).2 : ℝ) / 1000) *
              chebAntideriv (2 * r) (((pairs.getD i (0, 0)).1 : ℝ) / 256) := by
        have hziplen : (st.zip st2rp1).length = pairs.length := by
          simp [st2rp1, st2r, hlen]
        rw [sumList_eq_finset_sum, List.length_map, hziplen, Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hip : i < pairs.length := Finset.mem_range.mp hi
        have hist : i < st.length := hlen ▸ hip
        have hist2 : i < st2rp1.length := by simp [st2rp1, st2r, hist]
        have hget : (((st.zip st2rp1).map fun ((_, w, _, s2rm1), (_, _, _, s2rp1)) =>
            w * ((2 * (r : Int) - 1) * s2rp1 - (2 * (r : Int) + 1) * 65536 * s2rm1)).getD i 0) =
            (st.getD i (0, 0, 0, 0)).2.1 *
              ((2 * (r : Int) - 1) * (st2rp1.getD i (0, 0, 0, 0)).2.2.2 -
               (2 * (r : Int) + 1) * 65536 * (st.getD i (0, 0, 0, 0)).2.2.2) := by
          have hzlen : i < (st.zip st2rp1).length := by rw [hziplen]; exact hip
          have hgz : (st.zip st2rp1)[i] = (st[i], st2rp1[i]) := List.getElem_zip
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hzlen, List.getElem?_eq_getElem hist,
            List.getElem?_eq_getElem hist2, Option.map_some, Option.getD_some, hgz]
        rw [hget]
        obtain ⟨h1a, h2a, _, h4a⟩ := hinv i hip
        obtain ⟨_, _, _, h4b⟩ := hinv2 i hip
        push_cast
        rw [h2a, h4a, h4b, hpowNext]
        have hcheb : chebAntideriv (2 * r) (((pairs.getD i (0, 0)).1 : ℝ) / 256) =
            (chebT (2 * r + 1) (((pairs.getD i (0, 0)).1 : ℝ) / 256) / (2 * (r : ℝ) + 1) -
             chebT (2 * r - 1) (((pairs.getD i (0, 0)).1 : ℝ) / 256) / (2 * (r : ℝ) - 1)) / 2 := by
          obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
          have heq : 2 * (m + 1) = (2 * m) + 2 := by omega
          rw [heq, chebAntideriv]
          have ha : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
          have hb : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
          have h1 : ((2 * m + 3 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have h2 : ((2 * m + 1 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
          rw [h1, h2, ha, hb, ← heq]
        rw [hcheb]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hne1 : 2 * (r : ℝ) + 1 ≠ 0 := by linarith
        have hne2 : 2 * (r : ℝ) - 1 ≠ 0 := by linarith
        have hpow_rel : (256 : ℝ) ^ (2 * r + 1) = 65536 * (256 : ℝ) ^ (2 * r - 1) := by
          rw [show 2 * r + 1 = (2 * r - 1) + 2 by omega, pow_add]; ring
        rw [hpow_rel]
        have hne3 : (256 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
        field_simp
      rw [← hnum_eq]
      set N_r : ℝ := (sumList ((st.zip st2rp1).map fun ((_, w, _, s2rm1), (_, _, _, s2rp1)) =>
            w * ((2 * (r : Int) - 1) * s2rp1 - (2 * (r : Int) + 1) * 65536 * s2rm1)) : ℝ)
      set D_r : ℝ := ((1000 * (2 * (r : Int) + 1) * (2 * (r : Int) - 1) * (pow256 * 65536) : Int) :
        ℝ)
      have hDr_pos : 0 < D_r := hden_pos
      have hnat : ((Int.natAbs (S56 * sumList ((st.zip st2rp1).map fun ((_, w, _, s2rm1), (_, _, _,
        s2rp1)) =>
            w * ((2 * (r : Int) - 1) * s2rp1 - (2 * (r : Int) + 1) * 65536 * s2rm1)) -
          1000 * (2 * (r : Int) + 1) * (2 * (r : Int) - 1) * (pow256 * 65536) * approx.getD r 0) :
            ℕ) : ℝ) ≤
          ((Int.natAbs (1000 * (2 * (r : Int) + 1) * (2 * (r : Int) - 1) * (pow256 * 65536)) : ℕ) :
            ℝ) := by
        exact_mod_cast hok
      rw [natAbs_cast_real, natAbs_cast_real] at hnat
      have hnat' : |(S56 : ℝ) * N_r - D_r * ((approx.getD r 0 : Int) : ℝ)| ≤ D_r := by
        rw [Int.cast_sub, Int.cast_mul, Int.cast_mul] at hnat
        rwa [abs_of_pos hDr_pos] at hnat
      have hdiff : N_r / D_r - ((approx.getD r 0 : Int) : ℝ) / (S56 : ℝ) =
          ((S56 : ℝ) * N_r - D_r * ((approx.getD r 0 : Int) : ℝ)) / ((S56 : ℝ) * D_r) := by
        have h1 : D_r ≠ 0 := hDr_pos.ne'
        have h2 : (S56 : ℝ) ≠ 0 := hS56.ne'
        field_simp
      rw [hdiff, abs_div, abs_of_pos (mul_pos hS56 hDr_pos), div_le_div_iff₀ (mul_pos hS56 hDr_pos)
        hS56]
      nlinarith
    | succ t' =>
      have hstep := ih (r + 1) (pow256 * 65536) st2rp1 (by omega)
        (by push_cast; rw [hpow, show 2 * (r + 1) - 1 = (2 * r - 1) + 2 by omega, pow_add]; ring)
        (by simp [st2rp1, st2r, hlen])
        (fun i hi => by
          have := hinv2 i hi
          rwa [show 2 * (r + 1) - 2 = 2 * r by omega, show 2 * (r + 1) - 1 = 2 * r + 1 by omega])
        hnext t' (by omega)
      rwa [show r + 1 + t' = r + (t' + 1) by omega] at hstep

private lemma checkMomChunk_sound {lo hi : ℕ} (approx : List Int)
    (hchk : checkMomChunk lo hi approx = true) :
    ∀ r ≤ 80,
      |(∑ k ∈ Finset.Ico lo hi,
          2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k + 1))) -
       ((approx.getD r 0 : Int) : ℝ) / (S56 : ℝ)| ≤ 1 / (S56 : ℝ) := by
  set pairs := edgeChunkPairs lo hi
  change (Int.natAbs (S56 * (2 * sumList (pairs.map fun (e, w) => w * e)) - 256000 * approx.getD 0
    0) ≤
      Int.natAbs (256000 : Int)) &&
    checkChunkLoop approx 80 1 256 (pairs.map fun (e, w) => (e, w, (1 : Int), e)) = true at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hok0, hloop⟩
  have hplen : pairs.length = hi - lo := by simp [pairs, edgeChunkPairs]
  have hpget : ∀ i < hi - lo,
      pairs.getD i (0, 0) =
        ((edgesNum.getD (lo + i + 1) 0 : Int),
         (invPNum.getD (lo + i) 0 : Int) - (invPNum.getD (lo + i + 1) 0 : Int)) := by
    intro i hi'
    simp only [pairs, edgeChunkPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi', Option.map_some, Option.getD_some, Nat.add_sub_cancel]
  have hsum_rew : ∀ r,
      ∑ k ∈ Finset.Ico lo hi,
        2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k + 1)) =
      ∑ i ∈ Finset.range pairs.length,
        2 * (((pairs.getD i (0, 0)).2 : ℝ) / 1000) *
          chebAntideriv (2 * r) (((pairs.getD i (0, 0)).1 : ℝ) / 256) := by
    intro r
    rw [hplen, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [hpget i (Finset.mem_range.mp hi')]
    unfold binInvP binEdge invPDen
    push_cast; ring
  intro r hr
  rw [hsum_rew r]
  cases r with
  | zero =>
    have hS56 : (0 : ℝ) < (S56 : ℝ) := by unfold S56; norm_num
    have hsum0 :
        (2 * sumList (pairs.map fun (e, w) => w * e) : ℝ) / (256000 : ℝ) =
        ∑ i ∈ Finset.range pairs.length,
          2 * (((pairs.getD i (0, 0)).2 : ℝ) / 1000) *
            chebAntideriv 0 (((pairs.getD i (0, 0)).1 : ℝ) / 256) := by
      rw [sumList_eq_finset_sum, List.length_map, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi' => ?_
      have hi'' : i < pairs.length := Finset.mem_range.mp hi'
      have hget : (pairs.map fun (e, w) => w * e).getD i 0 =
          (pairs.getD i (0, 0)).2 * (pairs.getD i (0, 0)).1 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi'', Option.map_some, Option.getD_some]
      rw [hget, chebAntideriv]
      push_cast; ring
    rw [← hsum0]
    set N0 : ℝ := 2 * (sumList (pairs.map fun (e, w) => w * e) : ℝ)
    have hnat : ((Int.natAbs (S56 * (2 * sumList (pairs.map fun (e, w) => w * e)) -
          256000 * approx.getD 0 0) : ℕ) : ℝ) ≤ ((Int.natAbs (256000 : Int) : ℕ) : ℝ) := by
      exact_mod_cast hok0
    rw [natAbs_cast_real, natAbs_cast_real] at hnat
    have hnat' : |(S56 : ℝ) * N0 - 256000 * ((approx.getD 0 0 : Int) : ℝ)| ≤ 256000 := by
      have hcast : ((S56 * (2 * sumList (pairs.map fun (e, w) => w * e)) - 256000 * approx.getD 0 0
        : Int) : ℝ) =
          (S56 : ℝ) * N0 - 256000 * ((approx.getD 0 0 : Int) : ℝ) := by
        dsimp only [N0]; push_cast; ring
      rw [hcast] at hnat
      have h256 : |((256000 : Int) : ℝ)| = 256000 := by norm_num
      rwa [h256] at hnat
    have hpos2 : (0 : ℝ) < (S56 : ℝ) * 256000 := mul_pos hS56 (by norm_num)
    have hdiff : N0 / 256000 - ((approx.getD 0 0 : Int) : ℝ) / (S56 : ℝ) =
        ((S56 : ℝ) * N0 - 256000 * ((approx.getD 0 0 : Int) : ℝ)) / ((S56 : ℝ) * 256000) := by
      have h2 : (S56 : ℝ) ≠ 0 := hS56.ne'
      field_simp
    rw [hdiff, abs_div, abs_of_pos hpos2, div_le_div_iff₀ hpos2 hS56]
    nlinarith
  | succ m =>
    have hloop_res := checkChunkLoop_sound approx pairs 80 1 256 _
      le_rfl (by norm_num) (List.length_map _)
      (fun i hi' => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
        refine ⟨trivial, trivial, ?_, ?_⟩
        · simp [chebT]
        · simp [chebT]; ring)
      hloop m (by omega)
    rwa [show 1 + m = m + 1 by omega] at hloop_res

private lemma moment_approx_bound {r : ℕ} (hr : r ≤ 80) :
    |exactMoment r - ((momApprox.getD r 0 : Int) : ℝ) / (S52 : ℝ)| ≤ 1 / (S52 : ℝ) := by
  have hc0 := checkMomChunk_sound (lo := 0) (hi := 20) momChunk0 h_mom_chunk0 r hr
  have hc1 := checkMomChunk_sound (lo := 20) (hi := 40) momChunk1 h_mom_chunk1 r hr
  have hc2 := checkMomChunk_sound (lo := 40) (hi := 60) momChunk2 h_mom_chunk2 r hr
  have hc3 := checkMomChunk_sound (lo := 60) (hi := 78) momChunk3 h_mom_chunk3 r hr
  have hsplit :
      ∑ k ∈ Finset.range 78,
        2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k + 1)) =
      (∑ k ∈ Finset.Ico 0 20, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k
        + 1))) +
      (∑ k ∈ Finset.Ico 20 40, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) +
      (∑ k ∈ Finset.Ico 40 60, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) +
      (∑ k ∈ Finset.Ico 60 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 60) (by omega : 60 ≤ 78),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 40) (by omega : 40 ≤ 60),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 20) (by omega : 20 ≤ 40)]
  have hcomb := all_range_true h_mom_combine (by omega : r < 81)
  have hS56_eq : (S56 : ℝ) = 16 * (S52 : ℝ) := by unfold S56 S52; norm_num
  have hS52_pos : (0 : ℝ) < (S52 : ℝ) := by unfold S52; norm_num
  have hS56_pos : (0 : ℝ) < (S56 : ℝ) := by unfold S56; norm_num
  set sChunks : Int := momChunk0.getD r 0 + momChunk1.getD r 0 + momChunk2.getD r 0 +
    momChunk3.getD r 0
  have hchunk_err :
      |(∑ k ∈ Finset.range 78,
          2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k + 1))) -
       (sChunks : ℝ) / (S56 : ℝ)| ≤ 4 / (S56 : ℝ) := by
    rw [hsplit]
    dsimp only [sChunks]; push_cast
    have hrew :
        ((∑ k ∈ Finset.Ico 0 20, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
          (k + 1))) +
         (∑ k ∈ Finset.Ico 20 40, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r)
           (binEdge (k + 1))) +
         (∑ k ∈ Finset.Ico 40 60, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r)
           (binEdge (k + 1))) +
         (∑ k ∈ Finset.Ico 60 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r)
           (binEdge (k + 1)))) -
        ((momChunk0.getD r 0 : ℝ) + (momChunk1.getD r 0 : ℝ) + (momChunk2.getD r 0 : ℝ) +
          (momChunk3.getD r 0 : ℝ)) / (S56 : ℝ) =
        ((∑ k ∈ Finset.Ico 0 20, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
          (k + 1))) - (momChunk0.getD r 0 : ℝ) / (S56 : ℝ)) +
        ((∑ k ∈ Finset.Ico 20 40, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r)
          (binEdge (k + 1))) - (momChunk1.getD r 0 : ℝ) / (S56 : ℝ)) +
        ((∑ k ∈ Finset.Ico 40 60, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r)
          (binEdge (k + 1))) - (momChunk2.getD r 0 : ℝ) / (S56 : ℝ)) +
        ((∑ k ∈ Finset.Ico 60 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r)
          (binEdge (k + 1))) - (momChunk3.getD r 0 : ℝ) / (S56 : ℝ)) := by
      ring
    rw [hrew]
    have h1 := abs_add_le
      (((∑ k ∈ Finset.Ico 0 20, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) - (momChunk0.getD r 0 : ℝ) / (S56 : ℝ)) +
       ((∑ k ∈ Finset.Ico 20 40, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
         (k + 1))) - (momChunk1.getD r 0 : ℝ) / (S56 : ℝ)) +
       ((∑ k ∈ Finset.Ico 40 60, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
         (k + 1))) - (momChunk2.getD r 0 : ℝ) / (S56 : ℝ)))
      ((∑ k ∈ Finset.Ico 60 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) - (momChunk3.getD r 0 : ℝ) / (S56 : ℝ))
    have h2 := abs_add_le
      (((∑ k ∈ Finset.Ico 0 20, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) - (momChunk0.getD r 0 : ℝ) / (S56 : ℝ)) +
       ((∑ k ∈ Finset.Ico 20 40, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
         (k + 1))) - (momChunk1.getD r 0 : ℝ) / (S56 : ℝ)))
      ((∑ k ∈ Finset.Ico 40 60, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) - (momChunk2.getD r 0 : ℝ) / (S56 : ℝ))
    have h3 := abs_add_le
      ((∑ k ∈ Finset.Ico 0 20, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) - (momChunk0.getD r 0 : ℝ) / (S56 : ℝ))
      ((∑ k ∈ Finset.Ico 20 40, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) - (momChunk1.getD r 0 : ℝ) / (S56 : ℝ))
    have h4 : (1 : ℝ) / (S56 : ℝ) + 1 / (S56 : ℝ) + 1 / (S56 : ℝ) + 1 / (S56 : ℝ) = 4 / (S56 :
      ℝ) := by ring
    linarith
  have hcomb_err :
      |(sChunks : ℝ) / (S56 : ℝ) + 2 * binInvP 78 * chebAntideriv (2 * r) 1 -
       ((momApprox.getD r 0 : Int) : ℝ) / (S52 : ℝ)| ≤ 12 / (S56 : ℝ) := by
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcomb
      have hnat : ((Int.natAbs (1000 * sChunks + 2 * (invPNum.getD 78 0 : Int) * S56 -
          16000 * momApprox.getD 0 0) : ℕ) : ℝ) ≤ (12000 : ℝ) := by exact_mod_cast hcomb
      rw [natAbs_cast_real] at hnat
      push_cast at hnat
      have hval : (sChunks : ℝ) / (S56 : ℝ) + 2 * binInvP 78 * chebAntideriv 0 1 -
          ((momApprox.getD 0 0 : Int) : ℝ) / (S52 : ℝ) =
          (1000 * (sChunks : ℝ) + 2 * (invPNum.getD 78 0 : ℝ) * (S56 : ℝ) -
            16000 * ((momApprox.getD 0 0 : Int) : ℝ)) / (1000 * (S56 : ℝ)) := by
        unfold binInvP invPDen chebAntideriv; rw [hS56_eq]
        have : (S52 : ℝ) ≠ 0 := hS52_pos.ne'
        push_cast; field_simp; ring
      have hpos1000 : (0 : ℝ) < 1000 * (S56 : ℝ) := mul_pos (by norm_num) hS56_pos
      rw [hval, abs_div, abs_of_pos hpos1000, div_le_div_iff₀ hpos1000 hS56_pos]
      nlinarith
    | succ m =>
      have hne : ((m + 1) == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcomb
      set dEnd : Int := 1000 * (2 * ((m + 1 : ℕ) : Int) + 1) * (2 * ((m + 1 : ℕ) : Int) - 1)
      have hdEnd_pos : (0 : ℝ) < (dEnd : ℝ) := by
        dsimp only [dEnd]; push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hnat : ((Int.natAbs (dEnd * sChunks - 2 * (invPNum.getD 78 0 : Int) * S56 -
          16 * dEnd * momApprox.getD (m + 1) 0) : ℕ) : ℝ) ≤
          ((Int.natAbs (12 * dEnd) : ℕ) : ℝ) := by exact_mod_cast hcomb
      rw [natAbs_cast_real, natAbs_cast_real] at hnat
      push_cast at hnat
      rw [abs_of_pos (by linarith : (0 : ℝ) < 12 * (dEnd : ℝ))] at hnat
      have hcheb1 : chebAntideriv (2 * (m + 1)) 1 =
          -1 / ((2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) - 1)) := by
        have heq : 2 * (m + 1) = (2 * m) + 2 := by omega
        rw [heq, chebAntideriv, chebT_one, chebT_one]
        push_cast
        have h1 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
        have h2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have h3 : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
        have h4 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        field_simp; ring
      have hval : (sChunks : ℝ) / (S56 : ℝ) + 2 * binInvP 78 * chebAntideriv (2 * (m + 1)) 1 -
          ((momApprox.getD (m + 1) 0 : Int) : ℝ) / (S52 : ℝ) =
          ((dEnd : ℝ) * (sChunks : ℝ) - 2 * (invPNum.getD 78 0 : ℝ) * (S56 : ℝ) -
            16 * (dEnd : ℝ) * ((momApprox.getD (m + 1) 0 : Int) : ℝ)) / ((dEnd : ℝ) * (S56 : ℝ)) :=
              by
        rw [hcheb1, hS56_eq]
        unfold binInvP invPDen
        dsimp only [dEnd]
        push_cast
        have h1 : (S52 : ℝ) ≠ 0 := hS52_pos.ne'
        have h2 : 2 * ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
        have h3 : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        field_simp; ring
      rw [hval, abs_div, abs_of_pos (mul_pos hdEnd_pos hS56_pos),
        div_le_div_iff₀ (mul_pos hdEnd_pos hS56_pos) hS56_pos]
      nlinarith
  rw [exactMoment_abel]
  have htri := abs_add_le
    ((∑ k ∈ Finset.range 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k
      + 1))) -
     (sChunks : ℝ) / (S56 : ℝ))
    ((sChunks : ℝ) / (S56 : ℝ) + 2 * binInvP 78 * chebAntideriv (2 * r) 1 -
     ((momApprox.getD r 0 : Int) : ℝ) / (S52 : ℝ))
  have hrew : 2 * binInvP 78 * chebAntideriv (2 * r) 1 +
      (∑ k ∈ Finset.range 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge (k
        + 1))) -
      ((momApprox.getD r 0 : Int) : ℝ) / (S52 : ℝ) =
      ((∑ k ∈ Finset.range 78, 2 * (binInvP k - binInvP (k + 1)) * chebAntideriv (2 * r) (binEdge
        (k + 1))) -
       (sChunks : ℝ) / (S56 : ℝ)) +
      ((sChunks : ℝ) / (S56 : ℝ) + 2 * binInvP 78 * chebAntideriv (2 * r) 1 -
       ((momApprox.getD r 0 : Int) : ℝ) / (S52 : ℝ)) := by ring
  rw [hrew]
  have h16 : (4 : ℝ) / (S56 : ℝ) + 12 / (S56 : ℝ) = 1 / (S52 : ℝ) := by
    rw [hS56_eq]; have : (S52 : ℝ) ≠ 0 := hS52_pos.ne'; field_simp; ring
  linarith

private lemma gramE_approx_bound (j l : Fin 41) :
    |(∫ x in (-1 : ℝ)..1, invPFun x * (chebT (2 * j.val) x * chebT (2 * l.val) x)) -
     (((geTildeRows.getD j.val []).getD l.val 0 : Int) : ℝ) / (2 * (S52 : ℝ))| ≤ 1 / (S52 : ℝ) := by
  have hprod : (fun x => invPFun x * (chebT (2 * j.val) x * chebT (2 * l.val) x)) =
      fun x => (1 / 2 : ℝ) * (invPFun x * chebT (2 * (j.val + l.val)) x) +
               (1 / 2 : ℝ) * (invPFun x * chebT (2 * Int.natAbs ((j.val : Int) - l.val)) x) := by
    ext x
    have hmul := chebT_mul_chebT (2 * j.val) (2 * l.val) x
    have h1 : 2 * j.val + 2 * l.val = 2 * (j.val + l.val) := by omega
    have h2 : Int.natAbs (((2 * j.val : ℕ) : Int) - ((2 * l.val : ℕ) : Int)) = 2 * Int.natAbs
      ((j.val : Int) - l.val) := by
      omega
    rw [h1, h2] at hmul; have hmul' : chebT (2 * j.val) x * chebT (2 * l.val) x = (chebT (2 *
      (j.val + l.val)) x + chebT (2 * Int.natAbs ((j.val : Int) - l.val)) x) / 2 := by linarith
    rw [hmul']; ring
  rw [hprod, intervalIntegral.integral_add
      ((intervalIntegrable_invPFun_mul _ (continuous_chebT _)).const_mul _)
      ((intervalIntegrable_invPFun_mul _ (continuous_chebT _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hchk := all_range_true (all_range_true h_ge_tilde j.isLt) l.isLt
  simp only [beq_iff_eq] at hchk
  rw [hchk]
  have hm1 := moment_approx_bound (r := j.val + l.val) (by omega)
  have hm2 := moment_approx_bound (r := Int.natAbs ((j.val : Int) - l.val)) (by omega)
  unfold exactMoment at hm1 hm2
  push_cast
  have hrew :
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * (j.val + l.val)) x) +
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * Int.natAbs ((j.val : Int) - l.val))
        x) -
      (((momApprox.getD (j.val + l.val) 0 : Int) : ℝ) +
       ((momApprox.getD (Int.natAbs ((j.val : Int) - l.val)) 0 : Int) : ℝ)) / (2 * (S52 : ℝ)) =
      (1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * (j.val + l.val)) x) -
        ((momApprox.getD (j.val + l.val) 0 : Int) : ℝ) / (S52 : ℝ)) +
      (1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * Int.natAbs ((j.val : Int) -
        l.val)) x) -
        ((momApprox.getD (Int.natAbs ((j.val : Int) - l.val)) 0 : Int) : ℝ) / (S52 : ℝ)) := by ring
  rw [hrew]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have habs1 := abs_add_le
    ((1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * (j.val + l.val)) x) -
      ((momApprox.getD (j.val + l.val) 0 : Int) : ℝ) / (S52 : ℝ)))
    ((1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * Int.natAbs ((j.val : Int) - l.val))
      x) -
      ((momApprox.getD (Int.natAbs ((j.val : Int) - l.val)) 0 : Int) : ℝ) / (S52 : ℝ)))
  rw [abs_mul, abs_mul, abs_of_pos hhalf] at habs1
  linarith

private lemma gramO_approx_bound (j l : Fin 40) :
    |(∫ x in (-1 : ℝ)..1, invPFun x * (chebT (2 * j.val + 1) x * chebT (2 * l.val + 1) x)) -
     (((goTildeRows.getD j.val []).getD l.val 0 : Int) : ℝ) / (2 * (S52 : ℝ))| ≤ 1 / (S52 : ℝ) := by
  have hprod : (fun x => invPFun x * (chebT (2 * j.val + 1) x * chebT (2 * l.val + 1) x)) =
      fun x => (1 / 2 : ℝ) * (invPFun x * chebT (2 * (j.val + l.val + 1)) x) +
               (1 / 2 : ℝ) * (invPFun x * chebT (2 * Int.natAbs ((j.val : Int) - l.val)) x) := by
    ext x
    have hmul := chebT_mul_chebT (2 * j.val + 1) (2 * l.val + 1) x
    have h1 : (2 * j.val + 1) + (2 * l.val + 1) = 2 * (j.val + l.val + 1) := by omega
    have h2 : Int.natAbs (((2 * j.val + 1 : ℕ) : Int) - ((2 * l.val + 1 : ℕ) : Int)) =
        2 * Int.natAbs ((j.val : Int) - l.val) := by omega
    rw [h1, h2] at hmul; have hmul' : chebT (2 * j.val + 1) x * chebT (2 * l.val + 1) x = (chebT (2
      * (j.val + l.val + 1)) x + chebT (2 * Int.natAbs ((j.val : Int) - l.val)) x) / 2 := by
      linarith
    rw [hmul']; ring
  rw [hprod, intervalIntegral.integral_add
      ((intervalIntegrable_invPFun_mul _ (continuous_chebT _)).const_mul _)
      ((intervalIntegrable_invPFun_mul _ (continuous_chebT _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hchk := all_range_true (all_range_true h_go_tilde j.isLt) l.isLt
  simp only [beq_iff_eq] at hchk
  rw [hchk]
  have hm1 := moment_approx_bound (r := j.val + l.val + 1) (by omega)
  have hm2 := moment_approx_bound (r := Int.natAbs ((j.val : Int) - l.val)) (by omega)
  unfold exactMoment at hm1 hm2
  push_cast
  have hrew :
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * (j.val + l.val + 1)) x) +
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * Int.natAbs ((j.val : Int) - l.val))
        x) -
      (((momApprox.getD (j.val + l.val + 1) 0 : Int) : ℝ) +
       ((momApprox.getD (Int.natAbs ((j.val : Int) - l.val)) 0 : Int) : ℝ)) / (2 * (S52 : ℝ)) =
      (1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * (j.val + l.val + 1)) x) -
        ((momApprox.getD (j.val + l.val + 1) 0 : Int) : ℝ) / (S52 : ℝ)) +
      (1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * Int.natAbs ((j.val : Int) -
        l.val)) x) -
        ((momApprox.getD (Int.natAbs ((j.val : Int) - l.val)) 0 : Int) : ℝ) / (S52 : ℝ)) := by ring
  rw [hrew]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have habs1 := abs_add_le
    ((1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * (j.val + l.val + 1)) x) -
      ((momApprox.getD (j.val + l.val + 1) 0 : Int) : ℝ) / (S52 : ℝ)))
    ((1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, invPFun x * chebT (2 * Int.natAbs ((j.val : Int) - l.val))
      x) -
      ((momApprox.getD (Int.natAbs ((j.val : Int) - l.val)) 0 : Int) : ℝ) / (S52 : ℝ)))
  rw [abs_mul, abs_mul, abs_of_pos hhalf] at habs1
  linarith

/-! ### 5. Exact Checkpointed Bivariate Clenshaw Bridge -/

private lemma getD_addList (xs ys : List Int) (i : ℕ) :
    (addList xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList]
    | cons y ys =>
      cases i with
      | zero => simp [addList]
      | succ i' => simpa [addList] using ih ys i'

private lemma getD_subList (xs ys : List Int) (i : ℕ) :
    (subList xs ys).getD i 0 = xs.getD i 0 - ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil =>
    simp only [subList, List.getD_nil, Int.zero_sub]
    by_cases hi : i < ys.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.map_none, Option.getD_none,
          Int.neg_zero]
  | cons x xs ih =>
    cases ys with
    | nil => simp [subList]
    | cons y ys =>
      cases i with
      | zero => simp [subList]
      | succ i' => simpa [subList] using ih ys i'

private lemma getD_scaleList (k : Int) (xs : List Int) (i : ℕ) :
    (scaleList k xs).getD i 0 = k * xs.getD i 0 := by
  by_cases hi : i < xs.length
  · simp only [scaleList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  · simp only [scaleList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.map_none, Option.getD_none, Int.mul_zero]

private lemma getD_shift2Row (xs : List Int) (l : ℕ) :
    (shift2Row xs).getD l 0 =
      match l with
      | 0 => xs.getD 1 0
      | 1 => 2 * xs.getD 0 0 + xs.getD 2 0
      | r + 2 => xs.getD (r + 1) 0 + xs.getD (r + 3) 0 := by
  match xs with
  | [] => cases l with | zero => rfl | succ l' => cases l' <;> rfl
  | [a] =>
    cases l with
    | zero => simp [shift2Row]
    | succ l' => cases l' with | zero => simp [shift2Row] | succ r => simp [shift2Row]
  | a :: b :: rest =>
    cases l with
    | zero => simp [shift2Row]
    | succ l' =>
      cases l' with
      | zero =>
        simp only [shift2Row, List.getD_cons_succ, List.getD_cons_zero]
        cases rest <;> simp
      | succ r =>
        simp only [shift2Row, List.getD_cons_succ, getD_addList]
        have hdrop : (rest.drop 1).getD r 0 = rest.getD (r + 1) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1 r]
        rw [hdrop]

private lemma getMat_addMat (M1 M2 : List (List Int)) (j l : ℕ) :
    getMat (addMat M1 M2) j l = getMat M1 j l + getMat M2 j l := by
  unfold getMat
  induction M1 generalizing M2 j with
  | nil => simp [addMat]
  | cons r1 M1 ih =>
    cases M2 with
    | nil => simp [addMat]
    | cons r2 M2 =>
      cases j with
      | zero => exact getD_addList r1 r2 l
      | succ j' => simpa [addMat] using ih M2 j'

private lemma getMat_subMat (M1 M2 : List (List Int)) (j l : ℕ) :
    getMat (subMat M1 M2) j l = getMat M1 j l - getMat M2 j l := by
  unfold getMat
  induction M1 generalizing M2 j with
  | nil =>
    simp only [subMat, List.getD_nil, Int.zero_sub]
    by_cases hj : j < M2.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      by_cases hl : l < M2[j].length
      · simp only [List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
      · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hl),
          Option.map_none, Option.getD_none, Int.neg_zero]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.getD_none,
        List.getElem?_nil, Int.neg_zero]
  | cons r1 M1 ih =>
    cases M2 with
    | nil => simp [subMat]
    | cons r2 M2 =>
      cases j with
      | zero => exact getD_subList r1 r2 l
      | succ j' => simpa [subMat] using ih M2 j'

private lemma getMat_scaleMat (k : Int) (M : List (List Int)) (j l : ℕ) :
    getMat (scaleMat k M) j l = k * getMat M j l := by
  unfold getMat scaleMat
  by_cases hj : j < M.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    simpa [List.getD_eq_getElem?_getD] using getD_scaleList k M[j] l
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.getD_none,
      List.getElem?_nil, Int.mul_zero]

private lemma getMat_addE00 (c : Int) (M : List (List Int)) (j l : ℕ) :
    getMat (addE00 c M) j l = (if j = 0 ∧ l = 0 then c else 0) + getMat M j l := by
  unfold getMat
  match M with
  | [] =>
    cases j with
    | zero => cases l <;> simp [addE00]
    | succ j' => simp [addE00]
  | [] :: rest =>
    cases j with
    | zero => cases l <;> simp [addE00]
    | succ j' => simp [addE00]
  | (x :: xs) :: rest =>
    cases j with
    | zero => cases l with | zero => simp [addE00, Int.add_comm] | succ l' => simp [addE00]
    | succ j' => simp [addE00]

private lemma getMat_shift2Rows (M : List (List Int)) (j l : ℕ) :
    getMat (shift2Rows M) j l =
      match j with
      | 0 => getMat M 1 l
      | 1 => 2 * getMat M 0 l + getMat M 2 l
      | r + 2 => getMat M (r + 1) l + getMat M (r + 3) l := by
  unfold getMat
  match M with
  | [] => cases j with | zero => rfl | succ j' => cases j' <;> rfl
  | [r0] =>
    cases j with
    | zero => simp [shift2Rows]
    | succ j' =>
      cases j' with
      | zero => simp only [shift2Rows, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]; rw
          [getD_scaleList]; simp
      | succ r => simp [shift2Rows]
  | r0 :: r1 :: rest =>
    cases j with
    | zero => simp [shift2Rows]
    | succ j' =>
      cases j' with
      | zero =>
        simp only [shift2Rows, List.getD_cons_succ, List.getD_cons_zero, getD_addList,
          getD_scaleList]
        cases rest <;> simp
      | succ r =>
        simp only [shift2Rows, List.getD_cons_succ]
        have h := getMat_addMat (r1 :: rest) (rest.drop 1) r l
        unfold getMat at h
        rw [h]
        have hdrop : (rest.drop 1).getD r [] = rest.getD (r + 1) [] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1 r]
        rw [hdrop]

private lemma getMat_map_shift2Row (M : List (List Int)) (j l : ℕ) :
    getMat (M.map shift2Row) j l =
      match l with
      | 0 => getMat M j 1
      | 1 => 2 * getMat M j 0 + getMat M j 2
      | r + 2 => getMat M j (r + 1) + getMat M j (r + 3) := by
  unfold getMat
  by_cases hj : j < M.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    simpa [List.getD_eq_getElem?_getD] using getD_shift2Row M[j] l
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.getD_none,
      List.getElem?_nil]
    cases l with | zero => rfl | succ l' => cases l' <;> rfl

private lemma shift2_div_eq (f : ℕ → Int) (s : ℝ) (k : ℕ) :
    ((match k with
      | 0 => f 1
      | 1 => 2 * f 0 + f 2
      | r + 2 => f (r + 1) + f (r + 3) : Int) : ℝ) / (2 * s) =
      shiftCheb (fun i => (f i : ℝ) / s) k := by
  cases k with
  | zero => simp [shiftCheb]; ring
  | succ k' =>
    cases k' with
    | zero => simp [shiftCheb]; ring
    | succ r => simp [shiftCheb]; ring

private lemma getMat_mulXY2Mat_real (M : List (List Int)) (s : ℝ) (j l : ℕ) :
    (getMat (mulXY2Mat M) j l : ℝ) / (2 * s) =
      mulXY (fun a b => (getMat M a b : ℝ) / s) j l := by
  unfold mulXY2Mat mulXY
  rw [getMat_subMat, getMat_shift2Rows, getMat_map_shift2Row, Int.cast_sub, sub_div,
    shift2_div_eq (fun i => getMat M i l) s j, shift2_div_eq (fun i => getMat M j i) s l]

private lemma clenshawState_add (r n : ℕ) :
    clenshawState (r + n) = clenshawAdvance r n (clenshawState r) := by
  induction n generalizing r with
  | zero => simp [clenshawAdvance]
  | succ m ih =>
    rw [show r + (m + 1) = (r + 1) + m by omega, ih (r + 1)]
    rfl

private lemma clenshawState_80 : clenshawState 80 = (snap80A, snap80B) := by
  have h0 : clenshawState 0 = ([], []) := rfl
  have h15 : clenshawState 15 = (snap15A, snap15B) := by
    rw [show (15 : ℕ) = 0 + 15 by omega, clenshawState_add, h0, h_snap15]
  have h25 : clenshawState 25 = (snap25A, snap25B) := by
    rw [show (25 : ℕ) = 15 + 10 by omega, clenshawState_add, h15, h_snap25]
  have h40 : clenshawState 40 = (snap40A, snap40B) := by
    rw [show (40 : ℕ) = 25 + 15 by omega, clenshawState_add, h25, h_snap40]
  have h50 : clenshawState 50 = (snap50A, snap50B) := by
    rw [show (50 : ℕ) = 40 + 10 by omega, clenshawState_add, h40, h_snap50]
  have h58 : clenshawState 58 = (snap58A, snap58B) := by
    rw [show (58 : ℕ) = 50 + 8 by omega, clenshawState_add, h50, h_snap58]
  have h65 : clenshawState 65 = (snap65A, snap65B) := by
    rw [show (65 : ℕ) = 58 + 7 by omega, clenshawState_add, h58, h_snap65]
  have h71 : clenshawState 71 = (snap71A, snap71B) := by
    rw [show (71 : ℕ) = 65 + 6 by omega, clenshawState_add, h65, h_snap71]
  have h76 : clenshawState 76 = (snap76A, snap76B) := by
    rw [show (76 : ℕ) = 71 + 5 by omega, clenshawState_add, h71, h_snap76]
  rw [show (80 : ℕ) = 76 + 4 by omega, clenshawState_add, h76, h_snap80]

private lemma clenshawState_snd (r : ℕ) : (clenshawState (r + 1)).2 = (clenshawState r).1 := rfl

private lemma clenshawState_supp_pair (r : ℕ) :
    (∀ j l, r ≤ j + l → getMat (clenshawState r).1 j l = 0) ∧
    (∀ j l, r ≤ j + l + 1 → getMat (clenshawState r).2 j l = 0) := by
  induction r with
  | zero => simp [clenshawState, getMat]
  | succ m ih =>
    refine ⟨?_, fun j l hjl => ih.1 j l (by omega)⟩
    intro j l hjl
    simp only [clenshawState]
    unfold triStep
    rw [getMat_addE00, getMat_subMat, getMat_scaleMat]
    have h00 : ¬(j = 0 ∧ l = 0) := by omega
    simp only [h00, ↓reduceIte, zero_add]
    have hm2 : getMat (clenshawState m).2 j l = 0 := ih.2 j l (by omega)
    have hmul : getMat (mulXY2Mat (clenshawState m).1) j l = 0 := by
      unfold mulXY2Mat
      rw [getMat_subMat, getMat_shift2Rows, getMat_map_shift2Row]
      have h1 : (match j with
          | 0 => getMat (clenshawState m).1 1 l
          | 1 => 2 * getMat (clenshawState m).1 0 l + getMat (clenshawState m).1 2 l
          | r + 2 => getMat (clenshawState m).1 (r + 1) l + getMat (clenshawState m).1 (r + 3) l) =
              0 := by
        cases j with
        | zero => exact ih.1 1 l (by omega)
        | succ j' =>
          cases j' with
          | zero => rw [ih.1 0 l (by omega), ih.1 2 l (by omega)]; simp
          | succ r => dsimp only; rw [ih.1 (r + 1) l (by omega), ih.1 (r + 3) l (by omega)]; simp
      have h2 : (match l with
          | 0 => getMat (clenshawState m).1 j 1
          | 1 => 2 * getMat (clenshawState m).1 j 0 + getMat (clenshawState m).1 j 2
          | r + 2 => getMat (clenshawState m).1 j (r + 1) + getMat (clenshawState m).1 j (r + 3)) =
              0 := by
        cases l with
        | zero => exact ih.1 j 1 (by omega)
        | succ l' =>
          cases l' with
          | zero => rw [ih.1 j 0 (by omega), ih.1 j 2 (by omega)]; simp
          | succ r => dsimp only; rw [ih.1 j (r + 1) (by omega), ih.1 j (r + 3) (by omega)]; simp
      rw [h1, h2]; simp
    rw [hmul, hm2]; simp

/-- Decode an intermediate coefficient of the bivariate Clenshaw recurrence. -/
noncomputable def BReal (k j l : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ 80 then
    (getMat (clenshawState (81 - k)).1 j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ (80 - k))
  else 0

/-- Decode an entry in the resulting bivariate Chebyshev coefficient matrix. -/
noncomputable def DReal (j l : ℕ) : ℝ :=
  (getMat (finalStep snap80A snap80B) j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81)

private lemma wFun_sub_eq_bilinear (x y : ℝ) :
    wFun (x - y) =
      (∑ j ∈ Finset.range 41, ∑ l ∈ Finset.range 41,
        DReal (2 * j) (2 * l) * chebT (2 * j) x * chebT (2 * l) y) +
      (∑ j ∈ Finset.range 40, ∑ l ∈ Finset.range 40,
        DReal (2 * j + 1) (2 * l + 1) * chebT (2 * j + 1) x * chebT (2 * l + 1) y) := by
  unfold wFun
  apply weightPoly_eq_clenshaw_bilinear (K := 40) (q := qReal) (B := BReal) (D := DReal)
  · intro k hk j l
    unfold BReal
    have : ¬(1 ≤ k ∧ k ≤ 80) := by omega
    simp [this]
  · intro k j l hjl
    unfold BReal
    split_ifs with hk
    · rw [(clenshawState_supp_pair (81 - k)).1 j l (by omega)]; simp
    · rfl
  · intro k hk1 hk2 j l
    unfold BReal
    simp only [hk1, hk2, and_self, ↓reduceIte]
    set r := 80 - k
    have hr_succ : 81 - k = r + 1 := by omega
    have hk_eq : 80 - r = k := by omega
    rw [hr_succ]
    simp only [clenshawState, hk_eq]
    unfold triStep
    rw [getMat_addE00, getMat_subMat, getMat_scaleMat]
    have hmul_eq : (getMat (mulXY2Mat (clenshawState r).1) j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^
      r) =
        mulXY (fun a b =>
          if 1 ≤ k + 1 ∧ k + 1 ≤ 80 then
            (getMat (clenshawState (81 - (k + 1))).1 a b : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ (80 -
              (k + 1)))
          else 0) j l := by
      by_cases hk80 : k = 80
      · subst hk80
        have hr0 : r = 0 := rfl
        rw [hr0]
        have hmul0 : getMat (mulXY2Mat (clenshawState 0).1) j l = 0 := rfl
        rw [hmul0]
        have hfalse : ¬(1 ≤ 80 + 1 ∧ 80 + 1 ≤ 80) := by omega
        simp only [hfalse, ↓reduceIte, Int.cast_zero, zero_div]
        unfold mulXY; rcases j with _ | _ | j <;> rcases l with _ | _ | l <;> simp [shiftCheb]
      · have hk1' : 1 ≤ k + 1 ∧ k + 1 ≤ 80 := by omega
        have hr1 : 81 - (k + 1) = r := by omega
        have hr2 : 80 - (k + 1) = r - 1 := by omega
        have hpow : (qDen : ℝ) ^ 2 * (2 : ℝ) ^ r = 2 * ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ (r - 1)) := by
          have : r = (r - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hpow, getMat_mulXY2Mat_real]
        congr 1; ext a b
        simp only [hk1', and_self, ↓reduceIte, hr1, hr2]
    have hprev_eq : (4 * getMat (clenshawState r).2 j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ r) =
        if 1 ≤ k + 2 ∧ k + 2 ≤ 80 then
          (getMat (clenshawState (81 - (k + 2))).1 j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ (80 - (k
            + 2)))
        else 0 := by
      by_cases hk79 : k + 2 ≤ 80
      · have hk2' : 1 ≤ k + 2 ∧ k + 2 ≤ 80 := by omega
        simp only [hk2', and_self, ↓reduceIte]
        have hr_sub1 : r = (r - 1) + 1 := by omega
        have h81 : 81 - (k + 2) = r - 1 := by omega
        have h80 : 80 - (k + 2) = r - 2 := by omega
        rw [h81, h80]
        conv_lhs => rw [hr_sub1, clenshawState_snd]
        have hpow : (2 : ℝ) ^ ((r - 1) + 1) = 4 * (2 : ℝ) ^ (r - 2) := by
          rw [show (r - 1) + 1 = (r - 2) + 2 by omega, pow_add]; ring
        rw [hpow]; ring
      · have : ¬(1 ≤ k + 2 ∧ k + 2 ≤ 80) := by omega
        simp only [this, ↓reduceIte]
        have hr_le1 : r = 0 ∨ r = 1 := by omega
        rcases hr_le1 with hr0 | hr1
        · rw [hr0]; simp [clenshawState, getMat]
        · rw [hr1]; simp [clenshawState, getMat]
    have hcoeff_eq :
        ((if j = 0 ∧ l = 0 then (if k % 2 == 0 then aInt.getD (k / 2) 0 * (2 ^ r : Int) else 0)
          else 0 : Int) : ℝ) /
          ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ r) =
        if j = 0 ∧ l = 0 then (if k % 2 = 0 then autocorr 40 qReal (k / 2) else 0) else 0 := by
      by_cases hj0 : j = 0 ∧ l = 0
      · simp only [hj0, and_self, ↓reduceIte]
        by_cases hev : k % 2 = 0
        · simp only [beq_iff_eq, hev, ↓reduceIte]
          rw [autocorr_qReal (by omega)]
          unfold aReal
          push_cast
          have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
          field_simp
        · have hbeq : (k % 2 == 0) = false := by simp [hev]
          simp only [hbeq, hev, ↓reduceIte]; simp
      · simp [hj0]
    rw [Int.cast_add, Int.cast_sub, add_div, sub_div, hcoeff_eq, hmul_eq, ← hprev_eq]
    push_cast; ring
  · intro j l
    unfold DReal finalStep
    rw [getMat_addE00, getMat_subMat, getMat_scaleMat]
    have h80 := clenshawState_80
    have hB1 : ∀ a b, BReal 1 a b = (getMat snap80A a b : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 79) := by
      intro a b; unfold BReal; simp [h80]
    have hB2 : ∀ a b, BReal 2 a b = (getMat snap80B a b : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 78) := by
      intro a b; unfold BReal
      have h79 : (clenshawState 79).1 = snap80B := by
        have := congrArg Prod.snd h80
        simpa [clenshawState_snd] using this
      simp [h79]
    have hmul : (getMat (mulXY2Mat snap80A) j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81) =
        (1 / 2 : ℝ) * mulXY (BReal 1) j l := by
      have hpow : (qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81 = (2 * ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 79)) * 2 := by
        ring
      rw [hpow, ← div_div, getMat_mulXY2Mat_real]
      have : (fun a b => (getMat snap80A a b : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 79)) = BReal 1 := by
        ext a b; exact (hB1 a b).symm
      rw [this]; ring
    have hprev : (8 * getMat snap80B j l : ℝ) / ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81) = BReal 2 j l := by
      rw [hB2]; ring
    have h00 : ((if j = 0 ∧ l = 0 then aInt.getD 0 0 * (2 ^ 81 : Int) else 0 : Int) : ℝ) /
        ((qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81) = if j = 0 ∧ l = 0 then autocorr 40 qReal 0 else 0 := by
      by_cases hj0 : j = 0 ∧ l = 0
      · simp only [hj0, and_self, ↓reduceIte]
        rw [autocorr_qReal (by omega)]; unfold aReal; push_cast; ring
      · simp [hj0]
    rw [Int.cast_add, Int.cast_sub, add_div, sub_div, h00, hmul, ← hprev]
    push_cast; ring
  · intro j l hpar
    unfold DReal
    set D := finalStep snap80A snap80B
    have hDlen : D.length ≤ 81 := by
      have h := h_D_parity_0
      unfold checkDParityRange at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    by_cases hj : j < D.length
    · have hrow : checkDParityRow D j = true := by
        by_cases hj41 : j < 41
        · have h := h_D_parity_0
          unfold checkDParityRange at h
          simp only [Bool.and_eq_true] at h
          have := all_range_true h.2 hj41
          simpa using this
        · have h := h_D_parity_1
          unfold checkDParityRange at h
          simp only [Bool.and_eq_true] at h
          have := all_range_true h.2 (by omega : j - 41 < 81 - 41)
          rwa [show 41 + (j - 41) = j by omega] at this
      unfold checkDParityRow at hrow
      by_cases hl : l < (D.getD j []).length
      · have hcell := all_range_true hrow hl
        have hbeq : ((j + l) % 2 == 1) = true := beq_iff_eq.mpr hpar
        simp only [hbeq, ↓reduceIte, beq_iff_eq] at hcell
        unfold getMat; rw [hcell]; simp
      · unfold getMat
        have hzero : (D.getD j []).getD l 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl)]; rfl
        rw [hzero]; simp
    · unfold getMat
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        Option.getD_none, List.getElem?_nil, Int.cast_zero, zero_div]

private lemma de_approx_bound (j l : Fin 40) :
    |DReal (2 * (j.val + 1)) (2 * (l.val + 1)) -
     (((deApprox.getD j.val []).getD l.val 0 : Int) : ℝ) / (S52 : ℝ)| ≤ 1 / (S52 : ℝ) := by
  have hchk : Int.natAbs (S52 * ((finalStep snap80A snap80B).getD (2 * (j.val + 1)) []).getD (2 *
    (l.val + 1)) 0 -
      DDen * (deApprox.getD j.val []).getD l.val 0) ≤ Int.natAbs DDen := by
    have hrow : ∀ lo hi, lo ≤ j.val → j.val < hi → checkDeRows lo hi = true → Int.natAbs (S52 *
      ((finalStep snap80A snap80B).getD (2 * (j.val + 1)) []).getD (2 * (l.val + 1)) 0 - DDen *
      (deApprox.getD j.val []).getD l.val 0) ≤ Int.natAbs DDen := by
      intro lo hi hlo hhi hc
      have h1 := all_range_true hc (by omega : j.val - lo < hi - lo)
      rw [show lo + (j.val - lo) = j.val by omega] at h1
      have h2 := all_range_true h1 l.isLt
      exact decide_eq_true_eq.mp h2
    by_cases h10 : j.val < 10
    · exact hrow 0 10 (Nat.zero_le _) h10 h_de_rows0
    · by_cases h20 : j.val < 20
      · exact hrow 10 20 (by omega) h20 h_de_rows1
      · by_cases h30 : j.val < 30
        · exact hrow 20 30 (by omega) h30 h_de_rows2
        · exact hrow 30 40 (by omega) j.isLt h_de_rows3
  have hS52 : (0 : ℝ) < (S52 : ℝ) := by unfold S52; norm_num
  have hDDen_eq : (DDen : ℝ) = (qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81 := by
    unfold DDen qDenSq; push_cast; ring
  have hDDen_pos : (0 : ℝ) < (DDen : ℝ) := by rw [hDDen_eq]; have := qDen_pos; positivity
  have hnat : ((Int.natAbs (S52 * getMat (finalStep snap80A snap80B) (2 * (j.val + 1)) (2 * (l.val
    + 1)) -
      DDen * (deApprox.getD j.val []).getD l.val 0) : ℕ) : ℝ) ≤ ((Int.natAbs DDen : ℕ) : ℝ) := by
    exact_mod_cast hchk
  rw [natAbs_cast_real, natAbs_cast_real] at hnat
  push_cast at hnat
  rw [abs_of_pos hDDen_pos] at hnat
  unfold DReal
  rw [← hDDen_eq]
  have hdiff : (getMat (finalStep snap80A snap80B) (2 * (j.val + 1)) (2 * (l.val + 1)) : ℝ) / (DDen
    : ℝ) -
      (((deApprox.getD j.val []).getD l.val 0 : Int) : ℝ) / (S52 : ℝ) =
      ((S52 : ℝ) * (getMat (finalStep snap80A snap80B) (2 * (j.val + 1)) (2 * (l.val + 1)) : ℝ) -
       (DDen : ℝ) * (((deApprox.getD j.val []).getD l.val 0 : Int) : ℝ)) / ((S52 : ℝ) * (DDen :
         ℝ)) := by
    have h1 := hDDen_pos.ne'
    have h2 := hS52.ne'
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hS52 hDDen_pos),
    div_le_div_iff₀ (mul_pos hS52 hDDen_pos) hS52]
  nlinarith

private lemma do_approx_bound (j l : Fin 40) :
    |DReal (2 * j.val + 1) (2 * l.val + 1) -
     (((doApprox.getD j.val []).getD l.val 0 : Int) : ℝ) / (S52 : ℝ)| ≤ 1 / (S52 : ℝ) := by
  have hchk : Int.natAbs (S52 * ((finalStep snap80A snap80B).getD (2 * j.val + 1) []).getD (2 *
    l.val + 1) 0 -
      DDen * (doApprox.getD j.val []).getD l.val 0) ≤ Int.natAbs DDen := by
    have hrow : ∀ lo hi, lo ≤ j.val → j.val < hi → checkDoRows lo hi = true → Int.natAbs (S52 *
      ((finalStep snap80A snap80B).getD (2 * j.val + 1) []).getD (2 * l.val + 1) 0 - DDen *
      (doApprox.getD j.val []).getD l.val 0) ≤ Int.natAbs DDen := by
      intro lo hi hlo hhi hc
      have h1 := all_range_true hc (by omega : j.val - lo < hi - lo)
      rw [show lo + (j.val - lo) = j.val by omega] at h1
      have h2 := all_range_true h1 l.isLt
      exact decide_eq_true_eq.mp h2
    by_cases h10 : j.val < 10
    · exact hrow 0 10 (Nat.zero_le _) h10 h_do_rows0
    · by_cases h20 : j.val < 20
      · exact hrow 10 20 (by omega) h20 h_do_rows1
      · by_cases h30 : j.val < 30
        · exact hrow 20 30 (by omega) h30 h_do_rows2
        · exact hrow 30 40 (by omega) j.isLt h_do_rows3
  have hS52 : (0 : ℝ) < (S52 : ℝ) := by unfold S52; norm_num
  have hDDen_eq : (DDen : ℝ) = (qDen : ℝ) ^ 2 * (2 : ℝ) ^ 81 := by
    unfold DDen qDenSq; push_cast; ring
  have hDDen_pos : (0 : ℝ) < (DDen : ℝ) := by rw [hDDen_eq]; have := qDen_pos; positivity
  have hnat : ((Int.natAbs (S52 * getMat (finalStep snap80A snap80B) (2 * j.val + 1) (2 * l.val +
    1) -
      DDen * (doApprox.getD j.val []).getD l.val 0) : ℕ) : ℝ) ≤ ((Int.natAbs DDen : ℕ) : ℝ) := by
    exact_mod_cast hchk
  rw [natAbs_cast_real, natAbs_cast_real] at hnat
  push_cast at hnat
  rw [abs_of_pos hDDen_pos] at hnat
  unfold DReal
  rw [← hDDen_eq]
  have hdiff : (getMat (finalStep snap80A snap80B) (2 * j.val + 1) (2 * l.val + 1) : ℝ) / (DDen :
    ℝ) -
      (((doApprox.getD j.val []).getD l.val 0 : Int) : ℝ) / (S52 : ℝ) =
      ((S52 : ℝ) * (getMat (finalStep snap80A snap80B) (2 * j.val + 1) (2 * l.val + 1) : ℝ) -
       (DDen : ℝ) * (((doApprox.getD j.val []).getD l.val 0 : Int) : ℝ)) / ((S52 : ℝ) * (DDen :
         ℝ)) := by
    have h1 := hDDen_pos.ne'
    have h2 := hS52.ne'
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hS52 hDDen_pos),
    div_le_div_iff₀ (mul_pos hS52 hDDen_pos) hS52]
  nlinarith

/-! ### 6. 121-Bit Matrix Bridge & Positivity of Even / Odd Quadratic Forms -/

/-- Real even completion matrix decoded from its dyadic columns. -/
noncomputable def BeMat (p : Fin 41) (i : Fin 40) : ℝ :=
  (((beCols.getD i.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 34

/-- Real odd completion matrix decoded from its dyadic columns. -/
noncomputable def BoMat (p : Fin 40) (i : Fin 40) : ℝ :=
  (((boCols.getD i.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 34

/-- Real even diagonal-dominance factor decoded from its dyadic columns. -/
noncomputable def ReMat (p i : Fin 40) : ℝ :=
  (((reCols.getD i.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 42

/-- Real odd diagonal-dominance factor decoded from its dyadic columns. -/
noncomputable def RoMat (p i : Fin 40) : ℝ :=
  (((roCols.getD i.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 42

/-- Exact Gram matrix of the even Chebyshev polynomials with reciprocal weight. -/
noncomputable def GeMat (p q : Fin 41) : ℝ :=
  ∫ x in (-1 : ℝ)..1, invPFun x * (chebT (2 * p.val) x * chebT (2 * q.val) x)

/-- Exact Gram matrix of the odd Chebyshev polynomials with reciprocal weight. -/
noncomputable def GoMat (p q : Fin 40) : ℝ :=
  ∫ x in (-1 : ℝ)..1, invPFun x * (chebT (2 * p.val + 1) x * chebT (2 * q.val + 1) x)

/-- Rounded approximation to the even Gram matrix. -/
noncomputable def GeTildeMat (p q : Fin 41) : ℝ :=
  (((geTildeRows.getD p.val []).getD q.val 0 : Int) : ℝ) / (2 * (S52 : ℝ))

/-- Rounded approximation to the odd Gram matrix. -/
noncomputable def GoTildeMat (p q : Fin 40) : ℝ :=
  (((goTildeRows.getD p.val []).getD q.val 0 : Int) : ℝ) / (2 * (S52 : ℝ))

/-- Rounded even kernel coefficient block restricted to positive degrees. -/
noncomputable def DeTildeMat (i j : Fin 40) : ℝ :=
  (((deApprox.getD i.val []).getD j.val 0 : Int) : ℝ) / (S52 : ℝ)

/-- Rounded odd kernel coefficient block. -/
noncomputable def DoTildeMat (i j : Fin 40) : ℝ :=
  (((doApprox.getD i.val []).getD j.val 0 : Int) : ℝ) / (S52 : ℝ)

/-- Dyadic even remainder whose strict diagonal dominance is checked. -/
noncomputable def EeMat (i j : Fin 40) : ℝ := (entryEe i.val j.val : ℝ) / (2 : ℝ) ^ 121
/-- Dyadic odd remainder whose strict diagonal dominance is checked. -/
noncomputable def EoMat (i j : Fin 40) : ℝ := (entryEo i.val j.val : ℝ) / (2 : ℝ) ^ 121

private lemma qeCol_eq (j : Fin 40) :
    geTildeRows.map (fun gRow => dotList gRow (beCols.getD j.val [])) = qeCols.getD j.val [] := by
  have hget : ∀ lo hi, lo ≤ j.val → j.val < hi → checkQeCols lo hi = true → geTildeRows.map (fun
    gRow => dotList gRow (beCols.getD j.val [])) = qeCols.getD j.val [] := by
    intro lo hi hlo hhi hc
    have h1 := all_range_true hc (by omega : j.val - lo < hi - lo)
    rw [show lo + (j.val - lo) = j.val by omega] at h1
    exact beq_iff_eq.mp h1
  by_cases h4 : j.val < 4
  · exact hget 0 4 (Nat.zero_le _) h4 h_qe_0
  · by_cases h8 : j.val < 8
    · exact hget 4 8 (by omega) h8 h_qe_1
    · by_cases h12 : j.val < 12
      · exact hget 8 12 (by omega) h12 h_qe_2
      · by_cases h16 : j.val < 16
        · exact hget 12 16 (by omega) h16 h_qe_3
        · by_cases h20 : j.val < 20
          · exact hget 16 20 (by omega) h20 h_qe_4
          · by_cases h24 : j.val < 24
            · exact hget 20 24 (by omega) h24 h_qe_5
            · by_cases h28 : j.val < 28
              · exact hget 24 28 (by omega) h28 h_qe_6
              · by_cases h32 : j.val < 32
                · exact hget 28 32 (by omega) h32 h_qe_7
                · by_cases h36 : j.val < 36
                  · exact hget 32 36 (by omega) h36 h_qe_8
                  · exact hget 36 40 (by omega) j.isLt h_qe_9

private lemma qoCol_eq (j : Fin 40) :
    goTildeRows.map (fun gRow => dotList gRow (boCols.getD j.val [])) = qoCols.getD j.val [] := by
  have hget : ∀ lo hi, lo ≤ j.val → j.val < hi → checkQoCols lo hi = true → goTildeRows.map (fun
    gRow => dotList gRow (boCols.getD j.val [])) = qoCols.getD j.val [] := by
    intro lo hi hlo hhi hc
    have h1 := all_range_true hc (by omega : j.val - lo < hi - lo)
    rw [show lo + (j.val - lo) = j.val by omega] at h1
    exact beq_iff_eq.mp h1
  by_cases h4 : j.val < 4
  · exact hget 0 4 (Nat.zero_le _) h4 h_qo_0
  · by_cases h8 : j.val < 8
    · exact hget 4 8 (by omega) h8 h_qo_1
    · by_cases h12 : j.val < 12
      · exact hget 8 12 (by omega) h12 h_qo_2
      · by_cases h16 : j.val < 16
        · exact hget 12 16 (by omega) h16 h_qo_3
        · by_cases h20 : j.val < 20
          · exact hget 16 20 (by omega) h20 h_qo_4
          · by_cases h24 : j.val < 24
            · exact hget 20 24 (by omega) h24 h_qo_5
            · by_cases h28 : j.val < 28
              · exact hget 24 28 (by omega) h28 h_qo_6
              · by_cases h32 : j.val < 32
                · exact hget 28 32 (by omega) h32 h_qo_7
                · by_cases h36 : j.val < 36
                  · exact hget 32 36 (by omega) h36 h_qo_8
                  · exact hget 36 40 (by omega) j.isLt h_qo_9

private lemma qeEntry_real (p : Fin 41) (j : Fin 40) :
    (((qeCols.getD j.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 87 =
      ∑ q : Fin 41, GeTildeMat p q * BeMat q j := by
  have hd := dims_unpack
  rw [← qeCol_eq j]
  have hp_len : p.val < geTildeRows.length := by rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact p.isLt
  have hget : (geTildeRows.map (fun gRow => dotList gRow (beCols.getD j.val []))).getD p.val 0 =
      dotList (geTildeRows.getD p.val []) (beCols.getD j.val []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hp_len, Option.map_some, Option.getD_some]
  rw [hget, dotList_eq_finset_sum _ _ (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 p.val p.isLt)
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 j.val j.isLt),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold GeTildeMat BeMat S52
  push_cast; ring

private lemma qoEntry_real (p : Fin 40) (j : Fin 40) :
    (((qoCols.getD j.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 87 =
      ∑ q : Fin 40, GoTildeMat p q * BoMat q j := by
  have hd := dims_unpack
  rw [← qoCol_eq j]
  have hp_len : p.val < goTildeRows.length := by rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact
    p.isLt
  have hget : (goTildeRows.map (fun gRow => dotList gRow (boCols.getD j.val []))).getD p.val 0 =
      dotList (goTildeRows.getD p.val []) (boCols.getD j.val []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hp_len, Option.map_some, Option.getD_some]
  rw [hget, dotList_eq_finset_sum _ _ (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 p.val p.isLt)
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 j.val j.isLt),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold GoTildeMat BoMat S52
  push_cast; ring

private lemma EeMat_eq (i j : Fin 40) :
    EeMat i j =
      BeMat ⟨i.val + 1, by omega⟩ j + BeMat ⟨j.val + 1, by omega⟩ i -
      (∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j) -
      (1 / 4 : ℝ) * DeTildeMat i j -
      ∑ p : Fin 40, ReMat p i * ReMat p j := by
  have hd := dims_unpack
  unfold EeMat entryEe
  push_cast
  have hbq : (dotList (beCols.getD i.val []) (qeCols.getD j.val []) : ℝ) / (2 : ℝ) ^ 121 =
      ∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j := by
    rw [dotList_eq_finset_sum _ _
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i.val i.isLt)
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 j.val j.isLt),
      ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsplit : (((beCols.getD i.val []).getD p.val 0 : Int) : ℝ) *
        (((qeCols.getD j.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 121 =
        BeMat p i * ((((qeCols.getD j.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 87) := by
      unfold BeMat; ring
    rw [hsplit, qeEntry_real p j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hrr : (dotList (reCols.getD i.val []) (reCols.getD j.val []) : ℝ) * (S37 : ℝ) / (2 : ℝ) ^
    121 =
      ∑ p : Fin 40, ReMat p i * ReMat p j := by
    rw [dotList_eq_finset_sum _ _
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i.val i.isLt)
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 j.val j.isLt),
      ← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold ReMat S37; push_cast; ring
  rw [sub_div, sub_div, sub_div, hbq, hrr]
  unfold BeMat DeTildeMat S87 S67 S52
  push_cast; ring

private lemma EoMat_eq (i j : Fin 40) :
    EoMat i j =
      BoMat i j + BoMat j i -
      (∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j) -
      (1 / 4 : ℝ) * DoTildeMat i j -
      (∑ p : Fin 40, RoMat p i * RoMat p j) +
      if i.val = 0 ∧ j.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0 := by
  have hd := dims_unpack
  unfold EoMat entryEo
  have hbq : (dotList (boCols.getD i.val []) (qoCols.getD j.val []) : ℝ) / (2 : ℝ) ^ 121 =
      ∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j := by
    rw [dotList_eq_finset_sum _ _
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i.val i.isLt)
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j.val j.isLt),
      ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsplit : (((boCols.getD i.val []).getD p.val 0 : Int) : ℝ) *
        (((qoCols.getD j.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 121 =
        BoMat p i * ((((qoCols.getD j.val []).getD p.val 0 : Int) : ℝ) / (2 : ℝ) ^ 87) := by
      unfold BoMat; ring
    rw [hsplit, qoEntry_real p j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hrr : (dotList (roCols.getD i.val []) (roCols.getD j.val []) : ℝ) * (S37 : ℝ) / (2 : ℝ) ^
    121 =
      ∑ p : Fin 40, RoMat p i * RoMat p j := by
    rw [dotList_eq_finset_sum _ _
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i.val i.isLt)
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 j.val j.isLt),
      ← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold RoMat S37; push_cast; ring
  have hgam : (((if (i.val == 0 && j.val == 0) = true then gammaDyad * S69 else 0 : Int) : ℝ)) / (2
    : ℝ) ^ 121 =
      if i.val = 0 ∧ j.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0 := by
    by_cases h0 : i.val = 0 ∧ j.val = 0
    · simp only [Bool.and_eq_true, beq_iff_eq, h0.1, h0.2, and_self, ↓reduceIte]
      unfold S69 S52; push_cast; norm_num; ring
    · have hbeq : (i.val == 0 && j.val == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        tauto
      simp only [hbeq, Bool.false_eq_true, h0, ↓reduceIte, Int.cast_zero, zero_div]
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, add_div, sub_div, sub_div, sub_div,
    hbq, hgam]
  rw [show ((dotList (roCols.getD i.val []) (roCols.getD j.val []) * S37 : Int) : ℝ) / (2 : ℝ) ^
    121 =
      (dotList (roCols.getD i.val []) (roCols.getD j.val []) : ℝ) * (S37 : ℝ) / (2 : ℝ) ^ 121 by
        push_cast; rfl, hrr]
  unfold BoMat DoTildeMat S87 S67 S52
  push_cast; ring

private lemma GeTildeMat_symm (p q : Fin 41) : GeTildeMat p q = GeTildeMat q p := by
  unfold GeTildeMat
  have h1 := beq_iff_eq.mp (all_range_true (all_range_true h_ge_tilde p.isLt) q.isLt)
  have h2 := beq_iff_eq.mp (all_range_true (all_range_true h_ge_tilde q.isLt) p.isLt)
  rw [h1, h2, Nat.add_comm p.val q.val, show Int.natAbs ((p.val : Int) - q.val) = Int.natAbs
    ((q.val : Int) - p.val) by omega]

private lemma GoTildeMat_symm (p q : Fin 40) : GoTildeMat p q = GoTildeMat q p := by
  unfold GoTildeMat
  have h1 := beq_iff_eq.mp (all_range_true (all_range_true h_go_tilde p.isLt) q.isLt)
  have h2 := beq_iff_eq.mp (all_range_true (all_range_true h_go_tilde q.isLt) p.isLt)
  rw [h1, h2, show p.val + q.val + 1 = q.val + p.val + 1 by omega,
    show Int.natAbs ((p.val : Int) - q.val) = Int.natAbs ((q.val : Int) - p.val) by omega]

private lemma DeTildeMat_symm (i j : Fin 40) : DeTildeMat i j = DeTildeMat j i := by
  unfold DeTildeMat
  have h := beq_iff_eq.mp (all_range_true (all_range_true h_de_symm i.isLt) j.isLt)
  rw [h]

private lemma DoTildeMat_symm (i j : Fin 40) : DoTildeMat i j = DoTildeMat j i := by
  unfold DoTildeMat
  have h := beq_iff_eq.mp (all_range_true (all_range_true h_do_symm i.isLt) j.isLt)
  rw [h]

private lemma EeMat_symm (i j : Fin 40) : EeMat i j = EeMat j i := by
  rw [EeMat_eq i j, EeMat_eq j i, DeTildeMat_symm i j]
  have h1 : ∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j =
      ∑ p : Fin 41, ∑ q : Fin 41, BeMat p j * GeTildeMat p q * BeMat q i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [GeTildeMat_symm p q]; ring
  have h2 : ∑ p : Fin 40, ReMat p i * ReMat p j = ∑ p : Fin 40, ReMat p j * ReMat p i :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [h1, h2]; ring

private lemma EoMat_symm (i j : Fin 40) : EoMat i j = EoMat j i := by
  rw [EoMat_eq i j, EoMat_eq j i, DoTildeMat_symm i j]
  have h1 : ∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j =
      ∑ p : Fin 40, ∑ q : Fin 40, BoMat p j * GoTildeMat p q * BoMat q i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [GoTildeMat_symm p q]; ring
  have h2 : ∑ p : Fin 40, RoMat p i * RoMat p j = ∑ p : Fin 40, RoMat p j * RoMat p i :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  have h3 : (if i.val = 0 ∧ j.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0) =
      if j.val = 0 ∧ i.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0 := by
    by_cases h : i.val = 0 ∧ j.val = 0 <;> simp [h, and_comm]
  rw [h1, h2, h3]; ring

private lemma dd_e_holds (i : Fin 40) :
    (∑ j ∈ Finset.univ.erase i, |EeMat i j|) + (deltaEInt : ℝ) / (2 : ℝ) ^ 121 ≤ EeMat i i := by
  have hchk : checkDdERowSimple i.val = true := by
    have hget : ∀ lo hi, lo ≤ i.val → i.val < hi → checkDdERange lo hi = true → checkDdERowSimple
      i.val = true := by
      intro lo hi hlo hhi hc
      have h1 := all_range_true hc (by omega : i.val - lo < hi - lo)
      rwa [show lo + (i.val - lo) = i.val by omega] at h1
    by_cases h4 : i.val < 4
    · exact hget 0 4 (Nat.zero_le _) h4 h_dd_e_0
    · by_cases h8 : i.val < 8
      · exact hget 4 8 (by omega) h8 h_dd_e_1
      · by_cases h12 : i.val < 12
        · exact hget 8 12 (by omega) h12 h_dd_e_2
        · by_cases h16 : i.val < 16
          · exact hget 12 16 (by omega) h16 h_dd_e_3
          · by_cases h20 : i.val < 20
            · exact hget 16 20 (by omega) h20 h_dd_e_4
            · by_cases h24 : i.val < 24
              · exact hget 20 24 (by omega) h24 h_dd_e_5
              · by_cases h28 : i.val < 28
                · exact hget 24 28 (by omega) h28 h_dd_e_6
                · by_cases h32 : i.val < 32
                  · exact hget 28 32 (by omega) h32 h_dd_e_7
                  · by_cases h36 : i.val < 36
                    · exact hget 32 36 (by omega) h36 h_dd_e_8
                    · exact hget 36 40 (by omega) i.isLt h_dd_e_9
  unfold checkDdERowSimple at hchk
  simp only [decide_eq_true_eq] at hchk
  have hcast := (Int.cast_le (R := ℝ)).mpr hchk
  rw [Int.cast_add, sumList_map_range, ← Fin.sum_univ_eq_sum_range] at hcast
  have hsum : ∑ j : Fin 40, (Int.cast (if (j.val == i.val) = true then (0 : Int) else (Int.natAbs
    (entryEe i.val j.val) : Int)) : ℝ) =
      ∑ j ∈ Finset.univ.erase i, |(entryEe i.val j.val : ℝ)| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hbeq : (j.val == i.val) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, natAbs_cast_real]
  rw [hsum] at hcast
  unfold EeMat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 121 := by positivity
  have habs : ∑ j ∈ Finset.univ.erase i, |(entryEe i.val j.val : ℝ) / (2 : ℝ) ^ 121| =
      (∑ j ∈ Finset.univ.erase i, |(entryEe i.val j.val : ℝ)|) / (2 : ℝ) ^ 121 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [abs_div, abs_of_pos hpos]
  rw [habs, ← add_div]
  exact (div_le_div_iff_of_pos_right hpos).mpr hcast

private lemma dd_o_holds (i : Fin 40) :
    (∑ j ∈ Finset.univ.erase i, |EoMat i j|) + (deltaOInt : ℝ) / (2 : ℝ) ^ 121 ≤ EoMat i i := by
  have hchk : checkDdORowSimple i.val = true := by
    have hget : ∀ lo hi, lo ≤ i.val → i.val < hi → checkDdORange lo hi = true → checkDdORowSimple
      i.val = true := by
      intro lo hi hlo hhi hc
      have h1 := all_range_true hc (by omega : i.val - lo < hi - lo)
      rwa [show lo + (i.val - lo) = i.val by omega] at h1
    by_cases h4 : i.val < 4
    · exact hget 0 4 (Nat.zero_le _) h4 h_dd_o_0
    · by_cases h8 : i.val < 8
      · exact hget 4 8 (by omega) h8 h_dd_o_1
      · by_cases h12 : i.val < 12
        · exact hget 8 12 (by omega) h12 h_dd_o_2
        · by_cases h16 : i.val < 16
          · exact hget 12 16 (by omega) h16 h_dd_o_3
          · by_cases h20 : i.val < 20
            · exact hget 16 20 (by omega) h20 h_dd_o_4
            · by_cases h24 : i.val < 24
              · exact hget 20 24 (by omega) h24 h_dd_o_5
              · by_cases h28 : i.val < 28
                · exact hget 24 28 (by omega) h28 h_dd_o_6
                · by_cases h32 : i.val < 32
                  · exact hget 28 32 (by omega) h32 h_dd_o_7
                  · by_cases h36 : i.val < 36
                    · exact hget 32 36 (by omega) h36 h_dd_o_8
                    · exact hget 36 40 (by omega) i.isLt h_dd_o_9
  unfold checkDdORowSimple at hchk
  simp only [decide_eq_true_eq] at hchk
  have hcast := (Int.cast_le (R := ℝ)).mpr hchk
  rw [Int.cast_add, sumList_map_range, ← Fin.sum_univ_eq_sum_range] at hcast
  have hsum : ∑ j : Fin 40, (Int.cast (if (j.val == i.val) = true then (0 : Int) else (Int.natAbs
    (entryEo i.val j.val) : Int)) : ℝ) =
      ∑ j ∈ Finset.univ.erase i, |(entryEo i.val j.val : ℝ)| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hbeq : (j.val == i.val) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, natAbs_cast_real]
  rw [hsum] at hcast
  unfold EoMat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 121 := by positivity
  have habs : ∑ j ∈ Finset.univ.erase i, |(entryEo i.val j.val : ℝ) / (2 : ℝ) ^ 121| =
      (∑ j ∈ Finset.univ.erase i, |(entryEo i.val j.val : ℝ)|) / (2 : ℝ) ^ 121 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [abs_div, abs_of_pos hpos]
  rw [habs, ← add_div]
  exact (div_le_div_iff_of_pos_right hpos).mpr hcast

private lemma deltaE_eq :
    (deltaEInt : ℝ) / (2 : ℝ) ^ 121 =
      (1 / (S52 : ℝ)) * 41 * (∑ p : Fin 41, ∑ i : Fin 40, (BeMat p i) ^ 2) +
      (1 / (4 * (S52 : ℝ))) * 40 := by
  have hd := dims_unpack
  have hfe := congrArg (fun x : Int => (x : ℝ)) h_frob_e
  push_cast at hfe
  rw [← hfe, frobSqMat_eq_finset_sum beCols
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2]
  rw [Finset.sum_comm]
  have hfrob : ∑ p : Fin 41, ∑ i : Fin 40, (BeMat p i) ^ 2 =
      (∑ p : Fin 41, ∑ i : Fin 40, (((beCols.getD i.val []).getD p.val 0 : Int) : ℝ) ^ 2) / (2 : ℝ)
        ^ 68 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold BeMat; ring
  rw [hfrob]
  unfold S52; push_cast; ring

private lemma deltaO_eq :
    (deltaOInt : ℝ) / (2 : ℝ) ^ 121 =
      (1 / (S52 : ℝ)) * 40 * (∑ p : Fin 40, ∑ i : Fin 40, (BoMat p i) ^ 2) +
      (1 / (4 * (S52 : ℝ))) * 40 := by
  have hd := dims_unpack
  have hfo := congrArg (fun x : Int => (x : ℝ)) h_frob_o
  push_cast at hfo
  rw [← hfo, frobSqMat_eq_finset_sum boCols
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2]
  rw [Finset.sum_comm]
  have hfrob : ∑ p : Fin 40, ∑ i : Fin 40, (BoMat p i) ^ 2 =
      (∑ p : Fin 40, ∑ i : Fin 40, (((boCols.getD i.val []).getD p.val 0 : Int) : ℝ) ^ 2) / (2 : ℝ)
        ^ 68 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold BoMat; ring
  rw [hfrob]
  unfold S52; push_cast; ring

private lemma even_quad_nonneg (z : Fin 40 → ℝ) :
    (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40,
      DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * z i * z j) ≤
    2 * (∑ p : Fin 40, (∑ i : Fin 40, BeMat ⟨p.val + 1, by omega⟩ i * z i) * z p) -
    ∑ p : Fin 41, ∑ q : Fin 41,
      (∑ i : Fin 40, BeMat p i * z i) * (∑ j : Fin 40, BeMat q j * z j) * GeMat p q := by
  have hdd := quad_form_ge_of_diag_dom EeMat ((deltaEInt : ℝ) / (2 : ℝ) ^ 121) EeMat_symm
    dd_e_holds z
  have hrr := quad_form_transpose_mul_self_nonneg ReMat z
  have hS52 : (0 : ℝ) < (S52 : ℝ) := by unfold S52; norm_num
  set u : Fin 41 → ℝ := fun p => ∑ i : Fin 40, BeMat p i * z i
  have hGerr := quad_form_abs_le_of_entry_bound (fun p q => GeMat p q - GeTildeMat p q)
    (by positivity : (0 : ℝ) ≤ 1 / (S52 : ℝ)) (fun p q => gramE_approx_bound p q) u
  have hufrob := sum_sq_matVec_le_frob BeMat z
  have hGerr' : |∑ p : Fin 41, ∑ q : Fin 41, (GeMat p q - GeTildeMat p q) * u p * u q| ≤
      (1 / (S52 : ℝ)) * 41 * (∑ p : Fin 41, ∑ i : Fin 40, (BeMat p i) ^ 2) * ∑ i : Fin 40, (z i) ^
        2 := by
    calc |∑ p : Fin 41, ∑ q : Fin 41, (GeMat p q - GeTildeMat p q) * u p * u q|
        ≤ (1 / (S52 : ℝ)) * (41 : ℝ) * ∑ p : Fin 41, (u p) ^ 2 := by simpa using hGerr
      _ ≤ (1 / (S52 : ℝ)) * (41 : ℝ) * ((∑ p : Fin 41, ∑ i : Fin 40, (BeMat p i) ^ 2) * ∑ i : Fin
        40, (z i) ^ 2) :=
          mul_le_mul_of_nonneg_left hufrob (by positivity)
      _ = _ := by ring
  have hDerr := quad_form_abs_le_of_entry_bound
    (fun i j : Fin 40 => (1 / 4 : ℝ) * (DReal (2 * (i.val + 1)) (2 * (j.val + 1)) - DeTildeMat i j))
    (by positivity : (0 : ℝ) ≤ 1 / (4 * (S52 : ℝ)))
    (fun i j => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have := de_approx_bound i j
      calc (1 / 4 : ℝ) * |DReal (2 * (i.val + 1)) (2 * (j.val + 1)) - DeTildeMat i j|
          ≤ (1 / 4 : ℝ) * (1 / (S52 : ℝ)) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 1 / (4 * (S52 : ℝ)) := by ring) z
  have halg :
      (2 * (∑ p : Fin 40, u ⟨p.val + 1, by omega⟩ * z p) -
       ∑ p : Fin 41, ∑ q : Fin 41, u p * u q * GeMat p q) -
      (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * z i *
        z j) =
      (∑ i : Fin 40, ∑ j : Fin 40, EeMat i j * z i * z j) +
      (∑ i : Fin 40, ∑ j : Fin 40, (∑ p : Fin 40, ReMat p i * ReMat p j) * z i * z j) -
      (∑ p : Fin 41, ∑ q : Fin 41, (GeMat p q - GeTildeMat p q) * u p * u q) -
      (∑ i : Fin 40, ∑ j : Fin 40,
        ((1 / 4 : ℝ) * (DReal (2 * (i.val + 1)) (2 * (j.val + 1)) - DeTildeMat i j)) * z i * z
          j) := by
    have hEsum : ∑ i : Fin 40, ∑ j : Fin 40, EeMat i j * z i * z j =
        2 * (∑ p : Fin 40, u ⟨p.val + 1, by omega⟩ * z p) -
        (∑ p : Fin 41, ∑ q : Fin 41, GeTildeMat p q * u p * u q) -
        (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DeTildeMat i j * z i * z j) -
        (∑ i : Fin 40, ∑ j : Fin 40, (∑ p : Fin 40, ReMat p i * ReMat p j) * z i * z j) := by
      simp_rw [EeMat_eq]
      have hBterm : ∑ i : Fin 40, ∑ j : Fin 40,
          (BeMat ⟨i.val + 1, by omega⟩ j + BeMat ⟨j.val + 1, by omega⟩ i) * z i * z j =
          2 * ∑ p : Fin 40, u ⟨p.val + 1, by omega⟩ * z p := by
        have h1 : ∀ i j : Fin 40,
            (BeMat ⟨i.val + 1, by omega⟩ j + BeMat ⟨j.val + 1, by omega⟩ i) * z i * z j =
            BeMat ⟨i.val + 1, by omega⟩ j * z j * z i + BeMat ⟨j.val + 1, by omega⟩ i * z i * z j :=
          fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        have ha : ∑ i : Fin 40, ∑ j : Fin 40, BeMat ⟨i.val + 1, by omega⟩ j * z j * z i =
            ∑ i : Fin 40, u ⟨i.val + 1, by omega⟩ * z i :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]
        have hb : ∑ i : Fin 40, ∑ j : Fin 40, BeMat ⟨j.val + 1, by omega⟩ i * z i * z j =
            ∑ j : Fin 40, u ⟨j.val + 1, by omega⟩ * z j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
        rw [ha, hb]; ring
      have hGterm : ∑ i : Fin 40, ∑ j : Fin 40,
          (∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j) * z i * z j =
          ∑ p : Fin 41, ∑ q : Fin 41, GeTildeMat p q * u p * u q := by
        have hLHS : ∑ i : Fin 40, ∑ j : Fin 40,
            (∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j) * z i * z j =
            ∑ i : Fin 40, ∑ j : Fin 40, ∑ p : Fin 41, ∑ q : Fin 41,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
        have hRHS : ∑ p : Fin 41, ∑ q : Fin 41, GeTildeMat p q * u p * u q =
            ∑ p : Fin 41, ∑ q : Fin 41, ∑ i : Fin 40, ∑ j : Fin 40,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          dsimp only [u]
          rw [Finset.mul_sum, Finset.sum_comm]
          rw [Finset.sum_comm]
          have hstep : ∀ x : Fin 40, (GeTildeMat p q * ∑ i : Fin 40, BeMat p i * z i) * (BeMat q x
            * z x) =
              ∑ i : Fin 40, BeMat p i * GeTildeMat p q * BeMat q x * z i * z x := by
            intro x
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hstep]
          exact Finset.sum_comm
        rw [hLHS, hRHS]
        calc ∑ i : Fin 40, ∑ j : Fin 40, ∑ p : Fin 41, ∑ q : Fin 41,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j
            = ∑ i : Fin 40, ∑ p : Fin 41, ∑ j : Fin 40, ∑ q : Fin 41,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ p : Fin 41, ∑ i : Fin 40, ∑ j : Fin 40, ∑ q : Fin 41,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j := Finset.sum_comm
          _ = ∑ p : Fin 41, ∑ i : Fin 40, ∑ q : Fin 41, ∑ j : Fin 40,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ p : Fin 41, ∑ q : Fin 41, ∑ i : Fin 40, ∑ j : Fin 40,
              BeMat p i * GeTildeMat p q * BeMat q j * z i * z j :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
      have hsplit : ∀ i j : Fin 40,
          (BeMat ⟨i.val + 1, by omega⟩ j + BeMat ⟨j.val + 1, by omega⟩ i -
           (∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j) -
           (1 / 4 : ℝ) * DeTildeMat i j -
           ∑ p : Fin 40, ReMat p i * ReMat p j) * z i * z j =
          (BeMat ⟨i.val + 1, by omega⟩ j + BeMat ⟨j.val + 1, by omega⟩ i) * z i * z j -
          (∑ p : Fin 41, ∑ q : Fin 41, BeMat p i * GeTildeMat p q * BeMat q j) * z i * z j -
          (1 / 4 : ℝ) * (DeTildeMat i j * z i * z j) -
          (∑ p : Fin 40, ReMat p i * ReMat p j) * z i * z j := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hBterm, hGterm]
    rw [hEsum]
    have hGd : ∑ p : Fin 41, ∑ q : Fin 41, (GeMat p q - GeTildeMat p q) * u p * u q =
        (∑ p : Fin 41, ∑ q : Fin 41, u p * u q * GeMat p q) -
        (∑ p : Fin 41, ∑ q : Fin 41, GeTildeMat p q * u p * u q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hDd : ∑ i : Fin 40, ∑ j : Fin 40,
        ((1 / 4 : ℝ) * (DReal (2 * (i.val + 1)) (2 * (j.val + 1)) - DeTildeMat i j)) * z i * z j =
        (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * z i
          * z j) -
        (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DeTildeMat i j * z i * z j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hGd, hDd]; ring
  have h1 := (abs_le.mp hGerr').2
  have h2 : (∑ i : Fin 40, ∑ j : Fin 40, ((1 / 4 : ℝ) * (DReal (2 * (i.val + 1)) (2 * (j.val + 1))
    - DeTildeMat i j)) * z i * z j) ≤ (1 / (4 * (S52 : ℝ))) * 40 * ∑ i : Fin 40, (z i) ^ 2 := by
    have := (abs_le.mp hDerr).2; push_cast at this; exact this
  rw [deltaE_eq] at hdd
  have hdd' : (1 / (S52 : ℝ)) * 41 * (∑ p : Fin 41, ∑ i : Fin 40, (BeMat p i) ^ 2) * ∑ i : Fin 40,
    (z i) ^ 2 +
      (1 / (4 * (S52 : ℝ))) * 40 * ∑ i : Fin 40, (z i) ^ 2 ≤ ∑ i : Fin 40, ∑ j : Fin 40, EeMat i j
        * z i * z j := by
    linarith
  linarith

private lemma odd_quad_nonneg (z : Fin 40 → ℝ) :
    (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40,
      DReal (2 * i.val + 1) (2 * j.val + 1) * z i * z j) ≤
    2 * (∑ p : Fin 40, (∑ i : Fin 40, BoMat p i * z i) * z p) -
    (∑ p : Fin 40, ∑ q : Fin 40,
      (∑ i : Fin 40, BoMat p i * z i) * (∑ j : Fin 40, BoMat q j * z j) * GoMat p q) +
    ((gammaNum : ℝ) / (gammaDen : ℝ)) * (z 0) ^ 2 := by
  have hdd := quad_form_ge_of_diag_dom EoMat ((deltaOInt : ℝ) / (2 : ℝ) ^ 121) EoMat_symm
    dd_o_holds z
  have hrr := quad_form_transpose_mul_self_nonneg RoMat z
  have hS52 : (0 : ℝ) < (S52 : ℝ) := by unfold S52; norm_num
  have hgam_le : (gammaDyad : ℝ) / (S52 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr h_gamma_dyad
    push_cast at h
    have hgd : (0 : ℝ) < (gammaDen : ℝ) := by unfold gammaDen; norm_num
    rw [div_le_div_iff₀ hS52 hgd]; linarith
  set u : Fin 40 → ℝ := fun p => ∑ i : Fin 40, BoMat p i * z i
  have hGerr := quad_form_abs_le_of_entry_bound (fun p q => GoMat p q - GoTildeMat p q)
    (by positivity : (0 : ℝ) ≤ 1 / (S52 : ℝ)) (fun p q => gramO_approx_bound p q) u
  have hufrob := sum_sq_matVec_le_frob BoMat z
  have hGerr' : |∑ p : Fin 40, ∑ q : Fin 40, (GoMat p q - GoTildeMat p q) * u p * u q| ≤
      (1 / (S52 : ℝ)) * 40 * (∑ p : Fin 40, ∑ i : Fin 40, (BoMat p i) ^ 2) * ∑ i : Fin 40, (z i) ^
        2 := by
    calc |∑ p : Fin 40, ∑ q : Fin 40, (GoMat p q - GoTildeMat p q) * u p * u q|
        ≤ (1 / (S52 : ℝ)) * (40 : ℝ) * ∑ p : Fin 40, (u p) ^ 2 := by simpa using hGerr
      _ ≤ (1 / (S52 : ℝ)) * (40 : ℝ) * ((∑ p : Fin 40, ∑ i : Fin 40, (BoMat p i) ^ 2) * ∑ i : Fin
        40, (z i) ^ 2) :=
          mul_le_mul_of_nonneg_left hufrob (by positivity)
      _ = _ := by ring
  have hDerr := quad_form_abs_le_of_entry_bound
    (fun i j : Fin 40 => (1 / 4 : ℝ) * (DReal (2 * i.val + 1) (2 * j.val + 1) - DoTildeMat i j))
    (by positivity : (0 : ℝ) ≤ 1 / (4 * (S52 : ℝ)))
    (fun i j => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have := do_approx_bound i j
      calc (1 / 4 : ℝ) * |DReal (2 * i.val + 1) (2 * j.val + 1) - DoTildeMat i j|
          ≤ (1 / 4 : ℝ) * (1 / (S52 : ℝ)) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 1 / (4 * (S52 : ℝ)) := by ring) z
  have halg :
      (2 * (∑ p : Fin 40, u p * z p) -
       ∑ p : Fin 40, ∑ q : Fin 40, u p * u q * GoMat p q) +
      ((gammaDyad : ℝ) / (S52 : ℝ)) * (z 0) ^ 2 -
      (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DReal (2 * i.val + 1) (2 * j.val + 1) * z i * z j)
        =
      (∑ i : Fin 40, ∑ j : Fin 40, EoMat i j * z i * z j) +
      (∑ i : Fin 40, ∑ j : Fin 40, (∑ p : Fin 40, RoMat p i * RoMat p j) * z i * z j) -
      (∑ p : Fin 40, ∑ q : Fin 40, (GoMat p q - GoTildeMat p q) * u p * u q) -
      (∑ i : Fin 40, ∑ j : Fin 40,
        ((1 / 4 : ℝ) * (DReal (2 * i.val + 1) (2 * j.val + 1) - DoTildeMat i j)) * z i * z j) := by
    have hEsum : ∑ i : Fin 40, ∑ j : Fin 40, EoMat i j * z i * z j =
        2 * (∑ p : Fin 40, u p * z p) -
        (∑ p : Fin 40, ∑ q : Fin 40, GoTildeMat p q * u p * u q) -
        (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DoTildeMat i j * z i * z j) -
        (∑ i : Fin 40, ∑ j : Fin 40, (∑ p : Fin 40, RoMat p i * RoMat p j) * z i * z j) +
        ((gammaDyad : ℝ) / (S52 : ℝ)) * (z 0) ^ 2 := by
      simp_rw [EoMat_eq]
      have hBterm : ∑ i : Fin 40, ∑ j : Fin 40, (BoMat i j + BoMat j i) * z i * z j =
          2 * ∑ p : Fin 40, u p * z p := by
        have h1 : ∀ i j : Fin 40, (BoMat i j + BoMat j i) * z i * z j =
            BoMat i j * z j * z i + BoMat j i * z i * z j := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        have ha : ∑ i : Fin 40, ∑ j : Fin 40, BoMat i j * z j * z i = ∑ i : Fin 40, u i * z i :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]
        have hb : ∑ i : Fin 40, ∑ j : Fin 40, BoMat j i * z i * z j = ∑ j : Fin 40, u j * z j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
        rw [ha, hb]; ring
      have hGterm : ∑ i : Fin 40, ∑ j : Fin 40,
          (∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j) * z i * z j =
          ∑ p : Fin 40, ∑ q : Fin 40, GoTildeMat p q * u p * u q := by
        have hLHS : ∑ i : Fin 40, ∑ j : Fin 40,
            (∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j) * z i * z j =
            ∑ i : Fin 40, ∑ j : Fin 40, ∑ p : Fin 40, ∑ q : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
        have hRHS : ∑ p : Fin 40, ∑ q : Fin 40, GoTildeMat p q * u p * u q =
            ∑ p : Fin 40, ∑ q : Fin 40, ∑ i : Fin 40, ∑ j : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          dsimp only [u]
          rw [Finset.mul_sum]
          have hstep : ∀ x : Fin 40, (GoTildeMat p q * ∑ i : Fin 40, BoMat p i * z i) * (BoMat q x
            * z x) =
              ∑ i : Fin 40, BoMat p i * GoTildeMat p q * BoMat q x * z i * z x := by
            intro x
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
          simp_rw [hstep]
          exact Finset.sum_comm
        rw [hLHS, hRHS]
        calc ∑ i : Fin 40, ∑ j : Fin 40, ∑ p : Fin 40, ∑ q : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j
            = ∑ i : Fin 40, ∑ p : Fin 40, ∑ j : Fin 40, ∑ q : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ p : Fin 40, ∑ i : Fin 40, ∑ j : Fin 40, ∑ q : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j := Finset.sum_comm
          _ = ∑ p : Fin 40, ∑ i : Fin 40, ∑ q : Fin 40, ∑ j : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ p : Fin 40, ∑ q : Fin 40, ∑ i : Fin 40, ∑ j : Fin 40,
              BoMat p i * GoTildeMat p q * BoMat q j * z i * z j :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
      have hgamTerm : ∑ i : Fin 40, ∑ j : Fin 40,
          (if i.val = 0 ∧ j.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0) * z i * z j =
          ((gammaDyad : ℝ) / (S52 : ℝ)) * (z 0) ^ 2 := by
        rw [Finset.sum_eq_single (0 : Fin 40)]
        · rw [Finset.sum_eq_single (0 : Fin 40)]
          · simp [sq, mul_assoc]
          · intro j _ hj
            have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [hne]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro i _ hi
          have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
          exact Finset.sum_eq_zero fun j _ => by simp [hne]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hsplit : ∀ i j : Fin 40,
          (BoMat i j + BoMat j i -
           (∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j) -
           (1 / 4 : ℝ) * DoTildeMat i j -
           (∑ p : Fin 40, RoMat p i * RoMat p j) +
           if i.val = 0 ∧ j.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0) * z i * z j =
          (BoMat i j + BoMat j i) * z i * z j -
          (∑ p : Fin 40, ∑ q : Fin 40, BoMat p i * GoTildeMat p q * BoMat q j) * z i * z j -
          (1 / 4 : ℝ) * (DoTildeMat i j * z i * z j) -
          (∑ p : Fin 40, RoMat p i * RoMat p j) * z i * z j +
          (if i.val = 0 ∧ j.val = 0 then (gammaDyad : ℝ) / (S52 : ℝ) else 0) * z i * z j :=
        fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hBterm, hGterm, hgamTerm]
    rw [hEsum]
    have hGd : ∑ p : Fin 40, ∑ q : Fin 40, (GoMat p q - GoTildeMat p q) * u p * u q =
        (∑ p : Fin 40, ∑ q : Fin 40, u p * u q * GoMat p q) -
        (∑ p : Fin 40, ∑ q : Fin 40, GoTildeMat p q * u p * u q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hDd : ∑ i : Fin 40, ∑ j : Fin 40,
        ((1 / 4 : ℝ) * (DReal (2 * i.val + 1) (2 * j.val + 1) - DoTildeMat i j)) * z i * z j =
        (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DReal (2 * i.val + 1) (2 * j.val + 1) * z i * z
          j) -
        (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40, DoTildeMat i j * z i * z j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hGd, hDd]; ring
  have h1 := (abs_le.mp hGerr').2
  have h2 : (∑ i : Fin 40, ∑ j : Fin 40, ((1 / 4 : ℝ) * (DReal (2 * i.val + 1) (2 * j.val + 1) -
    DoTildeMat i j)) * z i * z j) ≤ (1 / (4 * (S52 : ℝ))) * 40 * ∑ i : Fin 40, (z i) ^ 2 := by
    have := (abs_le.mp hDerr).2; push_cast at this; exact this
  have hgam_mul : ((gammaDyad : ℝ) / (S52 : ℝ)) * (z 0) ^ 2 ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ)) * (z 0) ^ 2 :=
    mul_le_mul_of_nonneg_right hgam_le (sq_nonneg _)
  rw [deltaO_eq] at hdd
  have hdd' : (1 / (S52 : ℝ)) * 40 * (∑ p : Fin 40, ∑ i : Fin 40, (BoMat p i) ^ 2) * ∑ i : Fin 40,
    (z i) ^ 2 +
      (1 / (4 * (S52 : ℝ))) * 40 * ∑ i : Fin 40, (z i) ^ 2 ≤ ∑ i : Fin 40, ∑ j : Fin 40, EoMat i j
        * z i * z j := by
    linarith
  linarith

/-! ### 7. Main Regime I Theorem -/

private lemma regime1_moment_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (hmu_lo : 0 ≤ muF N A) (hmu_hi : muF N A ≤ 81 / 25000) :
    let h : ℝ → ℝ := stepH N A B
    let ze : Fin 40 → ℝ := fun i => ∫ x in (-1 : ℝ)..1, chebT (2 * (i.val + 1)) x * h x
    let zo : Fin 40 → ℝ := fun i => ∫ x in (-1 : ℝ)..1, chebT (2 * i.val + 1) x * h x
    (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40,
      DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * ze i * ze j) +
    (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40,
      DReal (2 * i.val + 1) (2 * j.val + 1) * zo i * zo j) ≤
    (∫ x in (-1 : ℝ)..1, pFun x) +
    4 * ((gammaNum : ℝ) / (gammaDen : ℝ)) * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2 := by
  let h : ℝ → ℝ := stepH N A B
  let he : ℝ → ℝ := fun x => (h x + h (-x)) / 2
  let ho : ℝ → ℝ := fun x => (h x - h (-x)) / 2
  have h_meas : Measurable h := measurable_stepH N A B
  have he_meas : Measurable he := ((h_meas.add (h_meas.comp measurable_neg)).div_const 2)
  have ho_meas : Measurable ho := ((h_meas.sub (h_meas.comp measurable_neg)).div_const 2)
  have h_sq_le : ∀ x, h x ^ 2 ≤ 1 := fun x => stepH_sq_le_one hN hdisj hunion x
  have h_even_odd_sq : ∀ x, he x ^ 2 + ho x ^ 2 ≤ 1 := by
    intro x
    have hid : he x ^ 2 + ho x ^ 2 = (h x ^ 2 + h (-x) ^ 2) / 2 := by dsimp only [he, ho]; ring
    rw [hid]
    linarith [h_sq_le x, h_sq_le (-x)]
  have hi_phe : IntervalIntegrable (fun x => pFun x * he x ^ 2) volume (-1) 1 := by
    refine intervalIntegrable_bounded_on_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (measurable_pFun.mul (he_meas.pow_const 2))
      (C := ∑ b ∈ Finset.range 79, (binInvP b)⁻¹) fun x hx => ?_
    rw [abs_mul, abs_of_pos (pFun_pos hx), abs_of_nonneg (sq_nonneg _)]
    have h1 : he x ^ 2 ≤ 1 := by linarith [h_even_odd_sq x, sq_nonneg (ho x)]
    calc pFun x * he x ^ 2 ≤ pFun x * 1 := mul_le_mul_of_nonneg_left h1 (pFun_pos hx).le
      _ = pFun x := mul_one _
      _ ≤ _ := pFun_le_sum hx
  have hi_pho : IntervalIntegrable (fun x => pFun x * ho x ^ 2) volume (-1) 1 := by
    refine intervalIntegrable_bounded_on_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      (measurable_pFun.mul (ho_meas.pow_const 2))
      (C := ∑ b ∈ Finset.range 79, (binInvP b)⁻¹) fun x hx => ?_
    rw [abs_mul, abs_of_pos (pFun_pos hx), abs_of_nonneg (sq_nonneg _)]
    have h1 : ho x ^ 2 ≤ 1 := by linarith [h_even_odd_sq x, sq_nonneg (he x)]
    calc pFun x * ho x ^ 2 ≤ pFun x * 1 := mul_le_mul_of_nonneg_left h1 (pFun_pos hx).le
      _ = pFun x := mul_one _
      _ ≤ _ := pFun_le_sum hx
  have hi_p : IntervalIntegrable pFun volume (-1) 1 :=
    intervalIntegrable_bounded_on_Icc (by norm_num : (-1 : ℝ) ≤ 1) measurable_pFun
      (C := ∑ b ∈ Finset.range 79, (binInvP b)⁻¹) fun x hx => by
        rw [abs_of_pos (pFun_pos hx)]; exact pFun_le_sum hx
  have hp_sum_le :
      (∫ x in (-1 : ℝ)..1, pFun x * he x ^ 2) + (∫ x in (-1 : ℝ)..1, pFun x * ho x ^ 2) ≤
      ∫ x in (-1 : ℝ)..1, pFun x := by
    rw [← intervalIntegral.integral_add hi_phe hi_pho]
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) (hi_phe.add hi_pho) hi_p
      ?_
    intro x hx
    calc pFun x * he x ^ 2 + pFun x * ho x ^ 2 = pFun x * (he x ^ 2 + ho x ^ 2) := by ring
      _ ≤ pFun x * 1 := mul_le_mul_of_nonneg_left (h_even_odd_sq x) (pFun_pos hx).le
      _ = pFun x := mul_one _
  have hi_cheb_hneg : ∀ n : ℕ, IntervalIntegrable (fun x => chebT n x * h (-x)) volume (-1) 1 := by
    intro n
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_chebT n).continuousOn
    refine intervalIntegrable_bounded_on_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      ((continuous_chebT n).measurable.mul (h_meas.comp measurable_neg)) (C := max M 0) fun x hx =>
        ?_
    rw [abs_mul]
    have h1 : |chebT n x| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    have h2 : |h (-x)| ≤ 1 := by
      have hsq := h_sq_le (-x)
      nlinarith [sq_abs (h (-x)), abs_nonneg (h (-x))]
    calc |chebT n x| * |h (-x)| ≤ max M 0 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      _ = max M 0 := mul_one _
  have hint_even_h : ∀ k : ℕ,
      ∫ x in (-1 : ℝ)..1, chebT (2 * k) x * he x = ∫ x in (-1 : ℝ)..1, chebT (2 * k) x * h x := by
    intro k
    have hi1 : IntervalIntegrable (fun x => chebT (2 * k) x * h x) volume (-1) 1 :=
      intervalIntegrable_mul_stepH N A B _ (continuous_chebT _)
    have hi2 : IntervalIntegrable (fun x => chebT (2 * k) x * h (-x)) volume (-1) 1 :=
      hi_cheb_hneg (2 * k)
    have hneg_int : ∫ x in (-1 : ℝ)..1, chebT (2 * k) x * h (-x) =
        ∫ x in (-1 : ℝ)..1, chebT (2 * k) x * h x := by
      have hc := intervalIntegral.integral_comp_neg (f := fun x => chebT (2 * k) x * h x)
        (a := (-1 : ℝ)) (b := 1)
      simp only [neg_neg] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun x _ => by rw [chebT_even_neg]
    have hsplit : (fun x => chebT (2 * k) x * he x) =
        fun x => (1 / 2 : ℝ) * (chebT (2 * k) x * h x + chebT (2 * k) x * h (-x)) := by
      ext x; dsimp only [he]; ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      hneg_int]
    ring
  have hint_odd_h : ∀ k : ℕ,
      ∫ x in (-1 : ℝ)..1, chebT (2 * k + 1) x * ho x = ∫ x in (-1 : ℝ)..1, chebT (2 * k + 1) x * h
        x := by
    intro k
    have hi1 : IntervalIntegrable (fun x => chebT (2 * k + 1) x * h x) volume (-1) 1 :=
      intervalIntegrable_mul_stepH N A B _ (continuous_chebT _)
    have hi2 : IntervalIntegrable (fun x => chebT (2 * k + 1) x * h (-x)) volume (-1) 1 :=
      hi_cheb_hneg (2 * k + 1)
    have hneg_int : ∫ x in (-1 : ℝ)..1, chebT (2 * k + 1) x * h (-x) =
        -(∫ x in (-1 : ℝ)..1, chebT (2 * k + 1) x * h x) := by
      have hc := intervalIntegral.integral_comp_neg (f := fun x => chebT (2 * k + 1) x * h x)
        (a := (-1 : ℝ)) (b := 1)
      simp only [neg_neg] at hc
      have hcongr : ∫ x in (-1 : ℝ)..1, chebT (2 * k + 1) (-x) * h (-x) =
          -(∫ x in (-1 : ℝ)..1, chebT (2 * k + 1) x * h (-x)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun x _ => by rw [chebT_odd_neg]; ring
      linarith
    have hsplit : (fun x => chebT (2 * k + 1) x * ho x) =
        fun x => (1 / 2 : ℝ) * (chebT (2 * k + 1) x * h x - chebT (2 * k + 1) x * h (-x)) := by
      ext x; dsimp only [ho]; ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      hneg_int]
    ring
  let ze : Fin 40 → ℝ := fun i => ∫ x in (-1 : ℝ)..1, chebT (2 * (i.val + 1)) x * h x
  let zo : Fin 40 → ℝ := fun i => ∫ x in (-1 : ℝ)..1, chebT (2 * i.val + 1) x * h x
  let ce : Fin 41 → ℝ := fun p => ∑ i : Fin 40, BeMat p i * ze i
  let co : Fin 40 → ℝ := fun p => ∑ i : Fin 40, BoMat p i * zo i
  have hl2_e := l2_completion_general pFun invPFun he (fun p : Fin 41 => chebT (2 * p.val)) ce
    (fun x hx => pFun_pos hx) (fun x hx => pFun_mul_invPFun hx) hi_phe
    (fun p => by
      have hi1 := intervalIntegrable_mul_stepH N A B _ (continuous_chebT (2 * p.val))
      have hi2 : IntervalIntegrable (fun x => chebT (2 * p.val) x * h (-x)) volume (-1) 1 :=
        hi_cheb_hneg (2 * p.val)
      have hsplit : (fun x => chebT (2 * p.val) x * he x) =
          fun x => (1 / 2 : ℝ) * (chebT (2 * p.val) x * h x + chebT (2 * p.val) x * h (-x)) := by
        ext x; dsimp only [he]; ring
      rw [hsplit]; exact (hi1.add hi2).const_mul _)
    (fun p q => intervalIntegrable_invPFun_mul _ ((continuous_chebT _).mul (continuous_chebT _)))
  have hl2_o := l2_completion_general pFun invPFun ho (fun p : Fin 40 => chebT (2 * p.val + 1)) co
    (fun x hx => pFun_pos hx) (fun x hx => pFun_mul_invPFun hx) hi_pho
    (fun p => by
      have hi1 := intervalIntegrable_mul_stepH N A B _ (continuous_chebT (2 * p.val + 1))
      have hi2 : IntervalIntegrable (fun x => chebT (2 * p.val + 1) x * h (-x)) volume (-1) 1 :=
        hi_cheb_hneg (2 * p.val + 1)
      have hsplit : (fun x => chebT (2 * p.val + 1) x * ho x) =
          fun x => (1 / 2 : ℝ) * (chebT (2 * p.val + 1) x * h x - chebT (2 * p.val + 1) x * h
            (-x)) := by
        ext x; dsimp only [ho]; ring
      rw [hsplit]; exact (hi1.sub hi2).const_mul _)
    (fun p q => intervalIntegrable_invPFun_mul _ ((continuous_chebT _).mul (continuous_chebT _)))
  have hze0 : ∫ x in (-1 : ℝ)..1, chebT 0 x * he x = 0 := by
    rw [hint_even_h 0]
    simpa [chebT, h] using integral_stepH_eq_zero hN hdisj hunion hcard
  have hlin_e : ∑ p : Fin 41, ce p * ∫ x in (-1 : ℝ)..1, chebT (2 * p.val) x * he x =
      ∑ p : Fin 40, ce ⟨p.val + 1, by omega⟩ * ze p := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, mul_zero, hze0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.val_succ, hint_even_h (p.val + 1)]; rfl
  have hlin_o : ∑ p : Fin 40, co p * ∫ x in (-1 : ℝ)..1, chebT (2 * p.val + 1) x * ho x =
      ∑ p : Fin 40, co p * zo p :=
    Finset.sum_congr rfl fun p _ => by rw [hint_odd_h p.val]
  rw [hlin_e] at hl2_e
  rw [hlin_o] at hl2_o
  have hqe := even_quad_nonneg ze
  have hqo := odd_quad_nonneg zo
  have hzo0 : zo 0 = 2 * muF N A := by
    dsimp only [zo, h]
    simpa [chebT] using integral_x_mul_stepH hN hdisj hunion
  have hzo0_sq : (zo 0) ^ 2 ≤ 4 * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2 := by
    rw [hzo0]
    have hmu1 : (mu1Num : ℝ) / (mu1Den : ℝ) = 81 / 25000 := by unfold mu1Num mu1Den; norm_num
    rw [hmu1]; nlinarith
  have hgam_pos : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by unfold gammaNum gammaDen; norm_num
  have hquad_bound :
      (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40,
        DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * ze i * ze j) +
      (1 / 4 : ℝ) * (∑ i : Fin 40, ∑ j : Fin 40,
        DReal (2 * i.val + 1) (2 * j.val + 1) * zo i * zo j) ≤
      (∫ x in (-1 : ℝ)..1, pFun x) +
      4 * ((gammaNum : ℝ) / (gammaDen : ℝ)) * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2 := by
    have h1 : ((gammaNum : ℝ) / (gammaDen : ℝ)) * (zo 0) ^ 2 ≤
        4 * ((gammaNum : ℝ) / (gammaDen : ℝ)) * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2 := by
      nlinarith
    dsimp only [GeMat] at hqe
    dsimp only [GoMat] at hqo
    linarith
  exact hquad_bound

/-- **Regime I Lower Bound**: For any balanced partition $A \sqcup B = \{1, \dots, 2N\}$ with
$0 \le \mu_f \le 81/25000$, we have $\mathrm{MaxOverlap}(A, B) / N \ge 38058 / 100000$. -/
theorem regime1_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card)
    (hmu_lo : 0 ≤ muF N A) (hmu_hi : muF N A ≤ 81 / 25000) :
    (38058 : ℝ) / 100000 ≤ (MaxOverlap A B : ℝ) / N := by
  let h : ℝ → ℝ := stepH N A B
  let ze : Fin 40 → ℝ := fun i => ∫ x in (-1 : ℝ)..1, chebT (2 * (i.val + 1)) x * h x
  let zo : Fin 40 → ℝ := fun i => ∫ x in (-1 : ℝ)..1, chebT (2 * i.val + 1) x * h x
  have hquad_bound := regime1_moment_bound hN hdisj hunion hcard hmu_lo hmu_hi
  have hbilin := integral_even_kernel_mul_Lambda hN hdisj hunion wFun
    (continuous_weightPoly 40 qReal) (weightPoly_even 40 qReal)
  let ι := (Fin 41 × Fin 41) ⊕ (Fin 40 × Fin 40)
  let uFn : ι → ℝ → ℝ := fun
    | Sum.inl (j, l) => fun x => DReal (2 * j.val) (2 * l.val) * chebT (2 * j.val) x
    | Sum.inr (j, l) => fun x => DReal (2 * j.val + 1) (2 * l.val + 1) * chebT (2 * j.val + 1) x
  let vFn : ι → ℝ → ℝ := fun
    | Sum.inl (_, l) => fun y => chebT (2 * l.val) y
    | Sum.inr (_, l) => fun y => chebT (2 * l.val + 1) y
  have hsplit_w : ∀ x y, wFun (x - y) = ∑ k : ι, uFn k x * vFn k y := by
    intro x y
    rw [wFun_sub_eq_bilinear, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [uFn, vFn, mul_assoc]
    have h41 : ∑ j : Fin 41, ∑ l : Fin 41, DReal (2 * j.val) (2 * l.val) * (chebT (2 * j.val) x *
      chebT (2 * l.val) y) =
        ∑ j ∈ Finset.range 41, ∑ l ∈ Finset.range 41, DReal (2 * j) (2 * l) * (chebT (2 * j) x *
          chebT (2 * l) y) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ l : Fin 41, DReal (2 * j) (2 * l.val) * (chebT (2 *
        j) x * chebT (2 * l.val) y)) 41]
      exact Finset.sum_congr rfl fun j _ =>
        Fin.sum_univ_eq_sum_range (fun l => DReal (2 * j) (2 * l) * (chebT (2 * j) x * chebT (2 *
          l) y)) 41
    have h40 : ∑ j : Fin 40, ∑ l : Fin 40, DReal (2 * j.val + 1) (2 * l.val + 1) * (chebT (2 *
      j.val + 1) x * chebT (2 * l.val + 1) y) =
        ∑ j ∈ Finset.range 40, ∑ l ∈ Finset.range 40, DReal (2 * j + 1) (2 * l + 1) * (chebT (2 * j
          + 1) x * chebT (2 * l + 1) y) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ l : Fin 40, DReal (2 * j + 1) (2 * l.val + 1) *
        (chebT (2 * j + 1) x * chebT (2 * l.val + 1) y)) 40]
      exact Finset.sum_congr rfl fun j _ =>
        Fin.sum_univ_eq_sum_range (fun l => DReal (2 * j + 1) (2 * l + 1) * (chebT (2 * j + 1) x *
          chebT (2 * l + 1) y)) 40
    rw [h41, h40]
  have hdouble := signed_double_sum_of_finrank hN hunion (Finset.univ : Finset ι) wFun uFn vFn
    (fun k _ => by
      cases k
      all_goals exact continuous_const.mul (continuous_chebT _))
    (fun k _ => by
      cases k
      all_goals exact continuous_chebT _)
    hsplit_w
  rw [hdouble] at hbilin
  have hsum_ι :
      ∑ k : ι, (∫ x in (-1 : ℝ)..1, uFn k x * h x) * (∫ y in (-1 : ℝ)..1, vFn k y * h y) =
      (∑ i : Fin 40, ∑ j : Fin 40, DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * ze i * ze j) +
      (∑ i : Fin 40, ∑ j : Fin 40, DReal (2 * i.val + 1) (2 * j.val + 1) * zo i * zo j) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · have hzero : ∫ x in (-1 : ℝ)..1, chebT 0 x * h x = 0 := by
        simpa [chebT, h] using integral_stepH_eq_zero hN hdisj hunion hcard
      rw [Fin.sum_univ_succ]
      have h0row : ∑ l : Fin 41, (∫ x in (-1 : ℝ)..1, uFn (Sum.inl (0, l)) x * h x) *
          (∫ y in (-1 : ℝ)..1, vFn (Sum.inl (0, l)) y * h y) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        dsimp only [uFn, vFn, Fin.val_zero, mul_zero]
        rw [show (fun x => DReal 0 (2 * l.val) * chebT 0 x * h x) =
            fun x => DReal 0 (2 * l.val) * (chebT 0 x * h x) by ext x; ring,
          intervalIntegral.integral_const_mul, hzero, mul_zero, zero_mul]
      rw [h0row, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      have h0col : (∫ x in (-1 : ℝ)..1, uFn (Sum.inl (i.succ, 0)) x * h x) *
          (∫ y in (-1 : ℝ)..1, vFn (Sum.inl (i.succ, 0)) y * h y) = 0 := by
        dsimp only [uFn, vFn, Fin.val_zero, mul_zero]
        rw [hzero, mul_zero]
      rw [h0col, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [uFn, vFn, Fin.val_succ, ze]
      rw [show (fun x => DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * chebT (2 * (i.val + 1)) x * h
        x) =
          fun x => DReal (2 * (i.val + 1)) (2 * (j.val + 1)) * (chebT (2 * (i.val + 1)) x * h x) by
            ext x; ring,
        intervalIntegral.integral_const_mul]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [uFn, vFn, zo]
      rw [show (fun x => DReal (2 * i.val + 1) (2 * j.val + 1) * chebT (2 * i.val + 1) x * h x) =
          fun x => DReal (2 * i.val + 1) (2 * j.val + 1) * (chebT (2 * i.val + 1) x * h x) by
            ext x; ring,
        intervalIntegral.integral_const_mul]
  change ∫ t in (-2 : ℝ)..2, wFun t * Lambda N A B t =
      (1 / 4 : ℝ) * (∫ t in (-2 : ℝ)..2, (2 - |t|) * wFun t) -
      (1 / 4 : ℝ) * ∑ k : ι, (∫ x in (-1 : ℝ)..1, uFn k x * h x) * (∫ y in (-1 : ℝ)..1, vFn k y * h
        y)
    at hbilin
  rw [hsum_ι] at hbilin
  have hupper : ∫ t in (-2 : ℝ)..2, wFun t * Lambda N A B t ≤
      ((MaxOverlap A B : ℝ) / N) * ∫ t in (-2 : ℝ)..2, wFun t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ 2)
      (((continuous_weightPoly 40 qReal).mul (continuous_Lambda N A B)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_weightPoly 40 qReal)).intervalIntegrable _ _) ?_
    intro t ht
    have hw_nn : 0 ≤ wFun t := weightPoly_nonneg 40 qReal (abs_le.mpr ⟨ht.1, ht.2⟩)
    have hL_le := Lambda_le_maxOverlap_div hN A B t
    calc wFun t * Lambda N A B t ≤ wFun t * ((MaxOverlap A B : ℝ) / N) :=
          mul_le_mul_of_nonneg_left hL_le hw_nn
      _ = ((MaxOverlap A B : ℝ) / N) * wFun t := mul_comm _ _
  obtain ⟨hZw_lo, hZw_hi⟩ := integral_wFun_bounds
  have hIw_lo := integral_tent_wFun_ge
  have hp_hi := integral_pFun_le
  obtain ⟨hZw_int_pos, hscalar_int⟩ := h_scalar_ineq
  have hS60 := S60_pos
  have hZw_pos : 0 < ∫ t in (-2 : ℝ)..2, wFun t := by
    have hpos : (0 : ℝ) < (sumList zwLoTerms : ℝ) := by exact_mod_cast hZw_int_pos
    have : (0 : ℝ) < (sumList zwLoTerms : ℝ) / (S60 : ℝ) := div_pos hpos hS60
    linarith
  have hscalar_real :
      (38058 : ℝ) / 100000 * ((sumList zwHiTerms : ℝ) / (S60 : ℝ)) ≤
      (sumList iwLoTerms : ℝ) / (S60 : ℝ) - (sumList intPHiTerms : ℝ) / (S60 : ℝ) -
      4 * ((gammaNum : ℝ) / (gammaDen : ℝ)) * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2 := by
    have hc := (Int.cast_le (R := ℝ)).mpr hscalar_int
    push_cast at hc
    have hgd : (0 : ℝ) < (gammaDen : ℝ) := by unfold gammaDen; norm_num
    have hmd : (0 : ℝ) < (mu1Den : ℝ) := by unfold mu1Den; norm_num
    have hden : (0 : ℝ) < 100000 * (S60 : ℝ) * (gammaDen : ℝ) * (mu1Den : ℝ) ^ 2 := by positivity
    have hdiff :
        ((sumList iwLoTerms : ℝ) / (S60 : ℝ) - (sumList intPHiTerms : ℝ) / (S60 : ℝ) -
         4 * ((gammaNum : ℝ) / (gammaDen : ℝ)) * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2) -
        (38058 : ℝ) / 100000 * ((sumList zwHiTerms : ℝ) / (S60 : ℝ)) =
        (100000 * (((sumList iwLoTerms : ℝ) - (sumList intPHiTerms : ℝ)) * (gammaDen : ℝ) *
          ((mu1Den : ℝ) * (mu1Den : ℝ)) -
          4 * (gammaNum : ℝ) * ((mu1Num : ℝ) * (mu1Num : ℝ)) * (S60 : ℝ)) -
         38058 * (sumList zwHiTerms : ℝ) * (gammaDen : ℝ) * ((mu1Den : ℝ) * (mu1Den : ℝ))) /
        (100000 * (S60 : ℝ) * (gammaDen : ℝ) * (mu1Den : ℝ) ^ 2) := by
      have h1 := hS60.ne'; have h2 := hgd.ne'; have h3 := hmd.ne'
      field_simp
    have hnn : 0 ≤ ((sumList iwLoTerms : ℝ) / (S60 : ℝ) - (sumList intPHiTerms : ℝ) / (S60 : ℝ) -
         4 * ((gammaNum : ℝ) / (gammaDen : ℝ)) * ((mu1Num : ℝ) / (mu1Den : ℝ)) ^ 2) -
        (38058 : ℝ) / 100000 * ((sumList zwHiTerms : ℝ) / (S60 : ℝ)) := by
      rw [hdiff]
      exact div_nonneg (by linarith) hden.le
    linarith
  have hfinal_mul :
      (38058 : ℝ) / 100000 * (∫ t in (-2 : ℝ)..2, wFun t) ≤
      ((MaxOverlap A B : ℝ) / N) * (∫ t in (-2 : ℝ)..2, wFun t) := by
    have h1 : (38058 : ℝ) / 100000 * (∫ t in (-2 : ℝ)..2, wFun t) ≤
        (38058 : ℝ) / 100000 * ((sumList zwHiTerms : ℝ) / (S60 : ℝ)) :=
      mul_le_mul_of_nonneg_left hZw_hi (by norm_num)
    linarith
  exact le_of_mul_le_mul_right hfinal_mul hZw_pos

end Erdos36.Regime1
