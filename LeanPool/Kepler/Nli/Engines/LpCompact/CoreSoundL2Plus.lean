/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSound

/-!
# Core Sound L2Plus

Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus — Mathlib-side Soundness for `LpCompact.CoreL2Plus`.

Pure-additive companion to `CoreSound.lean` (compiled ONCE, ZERO modification to `CoreSound.lean`).
Proves:
1. `verifyDualCholWitness_pos` & `pCheckDualChol_pos`: pure `sq_nonneg` completing-the-square
   soundness for Dual-Shifted Cholesky (`S_L = 2^48`, `pS = 2^96`), requiring ZERO Cholesky
   existence or matrix theory!
2. `guardPrunedB_sound`, `guardActiveB_sound`, `guardMonoSafeB_sound`, `guardConcSafeB_sound`:
   soundness of optional affine pruning guards.
3. `checkLpTreeL2Plus_sound` & `checkLpTreeL2Plus_single_sound`: master recursive soundness for
   single-DAG and multi-DAG (`disj`) `LpTreeL2Plus` cover trees.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ qrToQ_def
  qrVal
  qrVal_le qrVal_lt qrVal_add qrVal_mul pqiMem FoldI)
open Kepler.Nli.Engines.OxCompact.PJet96 (JetEncl96 InBox taylor2_exact)


/-! ## 1. Elementary Integer/Real Arithmetic Helpers -/

private theorem l2_pS_pos_R : (0 : ℝ) < (OxI.pS : ℝ) := by norm_num [OxI.pS]
private theorem l2_pS_pos_I : (0 : Int) < (OxI.pS : Int) := by decide
private theorem l2_cholSL_pos_R : (0 : ℝ) < (cholSL : ℝ) := by norm_num [cholSL]
private theorem l2_cholSL_pos_I : (0 : Int) < cholSL := by decide
private theorem l2_cholSL_sq : (cholSL : ℝ) * (cholSL : ℝ) = (OxI.pS : ℝ) := by norm_num [cholSL,
  OxI.pS]
private theorem l2_cholTwoPS2_pos_I : (0 : Int) < cholTwoPS2 := by decide
private theorem l2_cholTwoPS2_R : (cholTwoPS2 : ℝ) = 2 * (OxI.pS : ℝ) * (OxI.pS : ℝ) := by
  unfold cholTwoPS2; push_cast; ring

private theorem l2_pFloorDiv_le (a b : Int) (hb : 0 < b) :
    ((pFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold pFloorDiv
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private theorem l2_div_le_pCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((pCeilDiv a b : Int) : ℝ) := by
  unfold pCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

private theorem l2_foldl_int_add_eq_sum {n : Nat} (f : Fin n → Int) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (init : Int),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hgen, zero_add, Fin.sum_univ_def]

private theorem l2_foldl_int_ite {n : Nat} (p : Fin n → Bool) (f : Fin n → Int) :
    (List.finRange n).foldl (fun acc i => if p i then acc + f i else acc) 0 =
      ∑ i : Fin n, if p i then f i else 0 := by
  rw [← l2_foldl_int_add_eq_sum]
  congr 1; funext acc i
  cases p i <;> simp

private theorem l2_pSymE_eq_eL (root : OxI.PJet 6) (i j : Fin 6) :
    pSymE root i j = root.eL i j := by
  unfold pSymE OxI.PJet.eL; rfl

private theorem l2_pSymE_comm (root : OxI.PJet 6) (i j : Fin 6) :
    pSymE root j i = pSymE root i j := by
  unfold pSymE
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := le_antisymm h1 h2; subst this; rfl
    · simp [h1, h2]
  · have h2 : j ≤ i := le_of_lt (lt_of_not_ge h1); simp [h1, h2]

private theorem l2_cholHMid_comm (root : OxI.PJet 6) (i j : Fin 6) :
    cholHMid root j i = cholHMid root i j := by
  unfold cholHMid; rw [l2_pSymE_comm]

private theorem l2_cholHRad_comm (root : OxI.PJet 6) (i j : Fin 6) :
    cholHRad root j i = cholHRad root i j := by
  unfold cholHRad; rw [l2_pSymE_comm]

private theorem l2_abs_mid_bound {lo hi m : Int} {v : ℝ}
    (hlo : (lo : ℝ) / (OxI.pS : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ) / (OxI.pS : ℝ)) :
    |v - (m : ℝ) / (OxI.pS : ℝ)| ≤ ((max (m - lo) (hi - m) : Int) : ℝ) / (OxI.pS : ℝ) := by
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  have h1 : ((m - lo : Int) : ℝ) ≤ ((max (m - lo) (hi - m) : Int) : ℝ) := by
    exact_mod_cast le_max_left (m - lo) (hi - m)
  have h2 : ((hi - m : Int) : ℝ) ≤ ((max (m - lo) (hi - m) : Int) : ℝ) := by
    exact_mod_cast le_max_right (m - lo) (hi - m)
  rw [Int.cast_sub] at h1 h2
  have hd1 := div_le_div_of_nonneg_right h1 (le_of_lt hpS)
  have hd2 := div_le_div_of_nonneg_right h2 (le_of_lt hpS)
  rw [sub_div] at hd1 hd2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem l2_abs_mid_bound0 {lo hi m : Int} {v : ℝ}
    (hlo : (lo : ℝ) / (OxI.pS : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ) / (OxI.pS : ℝ)) :
    |(m : ℝ) / (OxI.pS : ℝ) - v| ≤ ((max 0 (max (m - lo) (hi - m)) : Int) : ℝ) / (OxI.pS : ℝ) := by
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  have h1 := l2_abs_mid_bound (lo := lo) (hi := hi) (m := m) hlo hhi
  rw [abs_sub_comm] at h1
  have hle : ((max (m - lo) (hi - m) : Int) : ℝ) ≤ ((max 0 (max (m - lo) (hi - m)) : Int) : ℝ) := by
    exact_mod_cast le_max_right 0 (max (m - lo) (hi - m))
  exact le_trans h1 (div_le_div_of_nonneg_right hle (le_of_lt hpS))

/-- Weighted AM-GM helper: for `wi, wj > 0`, `2 |δi| |δj| ≤ (wj/wi) δi^2 + (wi/wj) δj^2`. -/
private theorem l2_weighted_amgm {wi wj di dj : ℝ} (hwi : 0 < wi) (hwj : 0 < wj) :
    2 * |di| * |dj| ≤ (wj / wi) * di ^ 2 + (wi / wj) * dj ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt (wj / wi) * |di| - Real.sqrt (wi / wj) * |dj|) ^ 2 := sq_nonneg _
  have hs1 : (Real.sqrt (wj / wi)) ^ 2 = wj / wi := Real.sq_sqrt (le_of_lt (div_pos hwj hwi))
  have hs2 : (Real.sqrt (wi / wj)) ^ 2 = wi / wj := Real.sq_sqrt (le_of_lt (div_pos hwi hwj))
  have hprod : Real.sqrt (wj / wi) * Real.sqrt (wi / wj) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos hwj hwi))]
    have h1 : (wj / wi) * (wi / wj) = 1 := by field_simp [ne_of_gt hwi, ne_of_gt hwj]
    rw [h1, Real.sqrt_one]
  have hexp : (Real.sqrt (wj / wi) * |di| - Real.sqrt (wi / wj) * |dj|) ^ 2 =
      (wj / wi) * di ^ 2 + (wi / wj) * dj ^ 2 - 2 * |di| * |dj| := by
    calc _ = (Real.sqrt (wj / wi)) ^ 2 * |di| ^ 2 + (Real.sqrt (wi / wj)) ^ 2 * |dj| ^ 2 -
             2 * (Real.sqrt (wj / wi) * Real.sqrt (wi / wj)) * |di| * |dj| := by ring
      _ = _ := by rw [hs1, hs2, hprod, sq_abs, sq_abs]; ring
  linarith

/-- Symmetrized off-diagonal quadratic lower bound. -/
private theorem l2_offdiag_sym_lb (wp : Fin 6 → OxI.PInt) (δ : Fin 6 → ℝ)
    (E R : Fin 6 → Fin 6 → ℝ)
    (hδ0 : ∀ i, cholActive wp i = false → δ i = 0)
    (hR_sym : ∀ i j, R j i = R i j)
    (hE_bd : ∀ i j, i ≠ j → cholActive wp i = true → cholActive wp j = true → |E i j| ≤ R i j) :
    -(∑ i : Fin 6, (if cholActive wp i then
        (∑ j : Fin 6, if j = i then (0 : ℝ) else if cholActive wp j then R i j * (((wp j).n : ℝ) /
          ((wp i).n : ℝ)) else 0)
        * (δ i) ^ 2 else 0)) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * E i j := by
  set A : Fin 6 → Fin 6 → ℝ := fun i j =>
    if j = i then 0 else if cholActive wp i && cholActive wp j then
      R i j * (((wp j).n : ℝ) / ((wp i).n : ℝ)) * (δ i) ^ 2
    else 0
  have hsumA : ∑ i : Fin 6, ∑ j : Fin 6, A i j =
      ∑ i : Fin 6, (if cholActive wp i then
        (∑ j : Fin 6, if j = i then (0 : ℝ) else if cholActive wp j then R i j * (((wp j).n : ℝ) /
          ((wp i).n : ℝ)) else 0)
        * (δ i) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hi : cholActive wp i
    · simp [A, hi]
    · simp only [↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [A, hji]
      · cases hj : cholActive wp j <;> simp [A, hji, hi, hj]
  have hswap : ∑ i : Fin 6, ∑ j : Fin 6, A j i = ∑ i : Fin 6, ∑ j : Fin 6, A i j := Finset.sum_comm
  have hcomb : -(∑ i : Fin 6, ∑ j : Fin 6, A i j) =
      ∑ i : Fin 6, ∑ j : Fin 6, (-(1 / 2 : ℝ) * (A i j + A j i)) := by
    have h1 : ∑ i : Fin 6, ∑ j : Fin 6, (-(1 / 2 : ℝ) * (A i j + A j i)) =
        -(1 / 2 : ℝ) * ((∑ i : Fin 6, ∑ j : Fin 6, A i j) + (∑ i : Fin 6, ∑ j : Fin 6, A j i)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hswap]; ring
  rw [← hsumA, hcomb]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp [A]
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, ↓reduceIte]
    cases hi : cholActive wp i
    · simp [A, hi, hδ0 i hi]
    · cases hj : cholActive wp j
      · simp [A, hj, hδ0 j hj]
      · simp only [A, hji, hij, hi, hj, Bool.and_self, ↓reduceIte]
        rw [hR_sym i j]
        have hwi : (0 : ℝ) < ((wp i).n : ℝ) := by
          unfold cholActive at hi; simp only [decide_eq_true_eq] at hi; exact_mod_cast hi
        have hwj : (0 : ℝ) < ((wp j).n : ℝ) := by
          unfold cholActive at hj; simp only [decide_eq_true_eq] at hj; exact_mod_cast hj
        have hRnn : 0 ≤ R i j := le_trans (abs_nonneg _) (hE_bd i j hij hi hj)
        have hamgm := l2_weighted_amgm (di := δ i) (dj := δ j) hwi hwj
        have habs : |δ i * δ j * E i j| ≤ R i j * (|δ i| * |δ j|) := by
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_left (hE_bd i j hij hi hj) (mul_nonneg (abs_nonneg (δ i))
            (abs_nonneg (δ j)))
          linarith
        have hneg := (abs_le.mp habs).1
        nlinarith

/-! ## 2. Factored Soundness Steps & `verifyDualCholWitness_pos` / `pCheckDualChol_pos` -/

private noncomputable def cholLR (wp : Fin 6 → OxI.PInt) (L : Fin 6 → Fin 6 → Int) (i k : Fin 6) : ℝ
  :=
  if (decide (k.val ≤ i.val) && cholActive wp k) = true then (L i k : ℝ) / (cholSL : ℝ) else 0

private noncomputable def cholDR (wp : Fin 6 → OxI.PInt) (D : Fin 6 → Int) (k : Fin 6) : ℝ :=
  if cholActive wp k = true then (D k : ℝ) / (OxI.pS : ℝ) else 0

private noncomputable def cholYR (wp : Fin 6 → OxI.PInt) (y : Fin 6 → Int) (k : Fin 6) : ℝ :=
  if cholActive wp k = true then (y k : ℝ) / (OxI.pS : ℝ) else 0

private noncomputable def cholMR (wp : Fin 6 → OxI.PInt) (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int)
    (i j : Fin 6) : ℝ :=
  ∑ k : Fin 6, cholLR wp L i k * cholLR wp L j k * cholDR wp D k

private theorem cholLR_eq_zero {wp L i k}
    (h : (decide (k.val ≤ i.val) && cholActive wp k) = false) :
    cholLR wp L i k = 0 := by
  unfold cholLR; rw [h]; simp

private theorem cholLR_eq_val {wp L i k}
    (h : (decide (k.val ≤ i.val) && cholActive wp k) = true) :
    cholLR wp L i k = (L i k : ℝ) / (cholSL : ℝ) := by
  unfold cholLR; rw [h]; simp

private theorem cholLR_of_not_le {wp L i k} (h : ¬ k.val ≤ i.val) :
    cholLR wp L i k = 0 := by
  unfold cholLR; simp [h]

private theorem l2_chol_stepA (wp : Fin 6 → OxI.PInt) (root : OxI.PJet 6)
    (L : Fin 6 → Fin 6 → Int) (y : Fin 6 → Int) (δ g : Fin 6 → ℝ)
    (hδ_bd : ∀ i, |δ i| ≤ ((wp i).n : ℝ) / (OxI.pS : ℝ))
    (hδ0 : ∀ i, cholActive wp i = false → δ i = 0)
    (hg_mem : ∀ i, pqiMem (root.g i) (g i)) :
    -(∑ i : Fin 6, (cholCostLinCoord wp root L y i : ℝ) / (OxI.pS : ℝ)) ≤
      (∑ i : Fin 6, δ i * g i) - ∑ i : Fin 6, δ i * (∑ k : Fin 6, cholLR wp L i k * cholYR wp y k)
        := by
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold cholCostLinCoord
  cases hi : cholActive wp i
  · simp [hδ0 i hi]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwi_pos_I : (0 : Int) < (wp i).n := by
      unfold cholActive at hi; simpa only [decide_eq_true_eq] using hi
    obtain ⟨hglo, hghi⟩ := hg_mem i
    have hrg_bd : |g i - (cholG0 root i : ℝ) / (OxI.pS : ℝ)| ≤ (cholRg root i : ℝ) / (OxI.pS : ℝ) :=
      l2_abs_mid_bound hglo hghi
    set p : Fin 6 → Bool := fun k => decide (k.val ≤ i.val) && cholActive wp k
    set sumLo := (List.finRange 6).foldl (fun acc k => if p k then acc + pFloorDiv (L i k * y k)
      cholSL else acc) 0
    set sumHi := (List.finRange 6).foldl (fun acc k => if p k then acc + pCeilDiv (L i k * y k)
      cholSL else acc) 0
    have hLy_lo : (sumLo : ℝ) / (OxI.pS : ℝ) ≤ ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k := by
      dsimp only [sumLo]; rw [l2_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · simp [cholLR_eq_zero hpk]
      · have hactk : cholActive wp k = true := by
          simp only [p, Bool.and_eq_true] at hpk; exact hpk.2
        simp only [cholLR_eq_val hpk, cholYR, hactk, ↓reduceIte]
        have hf := l2_pFloorDiv_le (L i k * y k) cholSL l2_cholSL_pos_I
        push_cast at hf
        have hdiv := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (y k : ℝ) / (cholSL : ℝ)) / (OxI.pS : ℝ) =
            ((L i k : ℝ) / (cholSL : ℝ)) * ((y k : ℝ) / (OxI.pS : ℝ)) := by ring
        linarith
    have hLy_hi : ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k ≤ (sumHi : ℝ) / (OxI.pS : ℝ) := by
      dsimp only [sumHi]; rw [l2_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · simp [cholLR_eq_zero hpk]
      · have hactk : cholActive wp k = true := by
          simp only [p, Bool.and_eq_true] at hpk; exact hpk.2
        simp only [cholLR_eq_val hpk, cholYR, hactk, ↓reduceIte]
        have hc := l2_div_le_pCeilDiv (L i k * y k) cholSL l2_cholSL_pos_I
        push_cast at hc
        have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (y k : ℝ) / (cholSL : ℝ)) / (OxI.pS : ℝ) =
            ((L i k : ℝ) / (cholSL : ℝ)) * ((y k : ℝ) / (OxI.pS : ℝ)) := by ring
        linarith
    set gres := max 0 (max (cholG0 root i - sumLo) (sumHi - cholG0 root i))
    have hgres_bd : |(cholG0 root i : ℝ) / (OxI.pS : ℝ) - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y
      k| ≤ (gres : ℝ) / (OxI.pS : ℝ) :=
      l2_abs_mid_bound0 hLy_lo hLy_hi
    have htot_diff : |g i - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k| ≤ ((gres + cholRg root i :
      Int) : ℝ) / (OxI.pS : ℝ) := by
      have htri := abs_add_le (g i - (cholG0 root i : ℝ) / (OxI.pS : ℝ))
        ((cholG0 root i : ℝ) / (OxI.pS : ℝ) - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k)
      have heq : (g i - (cholG0 root i : ℝ) / (OxI.pS : ℝ)) +
          ((cholG0 root i : ℝ) / (OxI.pS : ℝ) - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k) =
          g i - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k := by ring
      rw [heq] at htri
      rw [Int.cast_add, add_div]; linarith
    have hceil := l2_div_le_pCeilDiv ((gres + cholRg root i) * (wp i).n) (OxI.pS : Int) l2_pS_pos_I
    push_cast at hceil
    have hdiv := div_le_div_of_nonneg_right hceil (le_of_lt hpS)
    have hprod : |δ i * (g i - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k)| ≤
        ((pCeilDiv ((gres + cholRg root i) * (wp i).n) (OxI.pS : Int) : Int) : ℝ) / (OxI.pS : ℝ) :=
          by
      rw [abs_mul]
      have h1 := mul_le_mul (hδ_bd i) htot_diff (abs_nonneg _) (by positivity)
      have hrw : (((wp i).n : ℝ) / (OxI.pS : ℝ)) * (((gres + cholRg root i : Int) : ℝ) / (OxI.pS :
        ℝ)) =
          (((gres : ℝ) + (cholRg root i : ℝ)) * ((wp i).n : ℝ) / (OxI.pS : ℝ)) / (OxI.pS : ℝ) := by
        rw [Int.cast_add]; ring
      linarith
    have hneg := (abs_le.mp hprod).1
    have hsub_eq : δ i * g i - δ i * ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k =
        δ i * (g i - ∑ k : Fin 6, cholLR wp L i k * cholYR wp y k) := by ring
    linarith

private def cholEntryResidual (wp : Fin 6 → OxI.PInt) (root : OxI.PJet 6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i j : Fin 6) : Int :=
  let kmax := min i.val j.val
  let sLo := (List.finRange 6).foldl (fun a k =>
    if k.val ≤ kmax && cholActive wp k then a + pFloorDiv (L i k * L j k * D k) (OxI.pS : Int)
      else a) 0
  let sHi := (List.finRange 6).foldl (fun a k =>
    if k.val ≤ kmax && cholActive wp k then a + pCeilDiv (L i k * L j k * D k) (OxI.pS : Int) else
      a) 0
  let aij := cholHMid root i j
  max 0 (max (aij - sLo) (sHi - aij))

private noncomputable def cholEntryRadius (wp : Fin 6 → OxI.PInt) (root : OxI.PJet 6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i j : Fin 6) : ℝ :=
  (cholHRad root i j : ℝ) / (OxI.pS : ℝ) + (cholEntryResidual wp root L D i j : ℝ) / (OxI.pS : ℝ)

private theorem l2_chol_coordLower (wp : Fin 6 → OxI.PInt) (root : OxI.PJet 6)
    (lam1024 : Fin 6 → Nat) (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int)
    (δ : Fin 6 → ℝ) (H : Fin 6 → Fin 6 → ℝ)
    (hδ_bd : ∀ i, |δ i| ≤ ((wp i).n : ℝ) / (OxI.pS : ℝ))
    (hδ0 : ∀ i, cholActive wp i = false → δ i = 0)
    (hH_mem : ∀ i j, pqiMem (pSymE root i j) (H i j)) :
    let R_tot := cholEntryRadius wp root L D
    ∀ i : Fin 6,
      -((cholCostShCoord wp root lam1024 L D i : ℝ) / (OxI.pS : ℝ)) ≤
        (1 / 2 : ℝ) * ((H i i - cholMR wp L D i i) * (δ i) ^ 2 -
          (if cholActive wp i then
            (∑ j : Fin 6, if j = i then (0 : ℝ) else if cholActive wp j then R_tot i j * (((wp j).n
              : ℝ) / ((wp i).n : ℝ)) else 0)
            * (δ i) ^ 2 else 0)) := by
  intro R_tot
  let rM := cholEntryResidual wp root L D
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  intro i
  unfold cholCostShCoord
  cases hi : cholActive wp i
  · simp [hδ0 i hi]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwi_pos_I : (0 : Int) < (wp i).n := by
      unfold cholActive at hi; simpa only [decide_eq_true_eq] using hi
    have heii_lo : ((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ) ≤ H i i := by
      have hm := (hH_mem i i).1; simpa [pSymE] using hm
    set pi : Fin 6 → Bool := fun k => decide (k.val ≤ i.val) && cholActive wp k
    set mHiDiag := (List.finRange 6).foldl (fun acc k => if pi k then acc + pCeilDiv (L i k * L i
      k * D k) (OxI.pS : Int) else acc) 0
    have hMii_hi : cholMR wp L D i i ≤ (mHiDiag : ℝ) / (OxI.pS : ℝ) := by
      dsimp only [mHiDiag, cholMR]; rw [l2_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : pi k
      · simp [cholLR_eq_zero hpk]
      · have hactk : cholActive wp k = true := by simp only [pi, Bool.and_eq_true] at hpk; exact
        hpk.2
        simp only [cholLR_eq_val hpk, cholDR, hactk, ↓reduceIte]
        have hc := l2_div_le_pCeilDiv (L i k * L i k * D k) (OxI.pS : Int) l2_pS_pos_I
        push_cast at hc
        have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (L i k : ℝ) * (D k : ℝ) / (OxI.pS : ℝ)) / (OxI.pS : ℝ) =
            ((L i k : ℝ) / (cholSL : ℝ)) * ((L i k : ℝ) / (cholSL : ℝ)) * ((D k : ℝ) / (OxI.pS :
              ℝ)) := by
          rw [← l2_cholSL_sq]; ring
        linarith
    set qj : Fin 6 → Bool := fun j => !(j == i) && cholActive wp j
    set mOff := (List.finRange 6).foldl (fun acc j =>
      if j == i || !cholActive wp j then acc else acc + pCeilDiv (rM i j * (wp j).n) (wp i).n) 0
    have hoff_rad_eq : cholOffRad wp root i = ∑ j : Fin 6,
        if j = i then (0 : Int) else if cholActive wp j then pCeilDiv (cholHRad root i j * (wp
          j).n) (wp i).n else 0 := by
      rw [← l2_foldl_int_add_eq_sum]; unfold cholOffRad; congr 1; funext a j
      by_cases hji : j = i
      · simp [hji]
      · cases hj : cholActive wp j <;> simp [hji]
    have hmOff_eq : mOff = ∑ j : Fin 6,
        if j = i then (0 : Int) else if cholActive wp j then pCeilDiv (rM i j * (wp j).n) (wp i).n
          else 0 := by
      rw [← l2_foldl_int_add_eq_sum]; dsimp only [mOff]; congr 1; funext a j
      by_cases hji : j = i
      · simp [hji]
      · cases hj : cholActive wp j <;> simp [hji]
    have hR_sum_le : (∑ j : Fin 6, if j = i then (0 : ℝ) else if cholActive wp j then R_tot i j *
      (((wp j).n : ℝ) / ((wp i).n : ℝ)) else 0) ≤
        ((cholOffRad wp root i : ℝ) + (mOff : ℝ)) / (OxI.pS : ℝ) := by
      rw [add_div, hoff_rad_eq, hmOff_eq, Int.cast_sum, Int.cast_sum, Finset.sum_div,
        Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · cases hj : cholActive wp j
        · simp [hji]
        · simp only [hji, ↓reduceIte, R_tot, cholEntryRadius]
          have hc1 := l2_div_le_pCeilDiv (cholHRad root i j * (wp j).n) (wp i).n hwi_pos_I
          have hc2 := l2_div_le_pCeilDiv (rM i j * (wp j).n) (wp i).n hwi_pos_I
          push_cast at hc1 hc2
          have hd1 := div_le_div_of_nonneg_right hc1 (le_of_lt hpS)
          have hd2 := div_le_div_of_nonneg_right hc2 (le_of_lt hpS)
          have hrw1 : ((cholHRad root i j : ℝ) * ((wp j).n : ℝ) / ((wp i).n : ℝ)) / (OxI.pS : ℝ) =
              ((cholHRad root i j : ℝ) / (OxI.pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ)) := by
                ring
          have hrw2 : ((rM i j : ℝ) * ((wp j).n : ℝ) / ((wp i).n : ℝ)) / (OxI.pS : ℝ) =
              ((rM i j : ℝ) / (OxI.pS : ℝ)) * (((wp j).n : ℝ) / ((wp i).n : ℝ)) := by ring
          linarith
    set defI := cholDeficitCoord wp root lam1024 L D i
    have hdeq : defI = max 0 (mHiDiag + mOff - cholA wp root lam1024 i i) := by
      dsimp only [defI, cholDeficitCoord]; simp only [hi, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]; rfl
    have hdef_ge : (mHiDiag : ℝ) + (mOff : ℝ) - (cholA wp root lam1024 i i : ℝ) ≤ (defI : ℝ) := by
      rw [hdeq]; have h := le_max_right (0 : Int) (mHiDiag + mOff - cholA wp root lam1024 i i)
      exact_mod_cast h
    have hdef_nn : (0 : ℝ) ≤ (defI : ℝ) := by
      rw [hdeq]; exact_mod_cast le_max_left (0 : Int) (mHiDiag + mOff - cholA wp root lam1024 i i)
    have hAii : cholA wp root lam1024 i i = (root.e i i).lo.n - cholOffRad wp root i + (lam1024 i
      : Int) * cholLamScale := by
      unfold cholA; simp [hi]
    have hAiiR : (cholA wp root lam1024 i i : ℝ) =
        ((root.e i i).lo.n : ℝ) - (cholOffRad wp root i : ℝ) + (lam1024 i : ℝ) * (cholLamScale :
          ℝ) := by
      rw [hAii]; push_cast; ring
    have hcoeff_ge : -((((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) / (OxI.pS : ℝ)) ≤
        (H i i - cholMR wp L D i i) -
        (∑ j : Fin 6, if j = i then (0 : ℝ) else if cholActive wp j then R_tot i j * (((wp j).n :
          ℝ) / ((wp i).n : ℝ)) else 0) := by
      have hlin_num : ((mHiDiag : ℝ) + (mOff : ℝ) + (cholOffRad wp root i : ℝ) - ((root.e i
        i).lo.n : ℝ)) ≤
          (((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) := by push_cast; linarith
      have hdiv := div_le_div_of_nonneg_right hlin_num (le_of_lt hpS)
      have hsplit_div : ((mHiDiag : ℝ) + (mOff : ℝ) + (cholOffRad wp root i : ℝ) - ((root.e i
        i).lo.n : ℝ)) / (OxI.pS : ℝ) =
          (mHiDiag : ℝ) / (OxI.pS : ℝ) + ((cholOffRad wp root i : ℝ) + (mOff : ℝ)) / (OxI.pS : ℝ)
            - ((root.e i i).lo.n : ℝ) / (OxI.pS : ℝ) := by ring
      linarith
    have hlam_nn : (0 : ℝ) ≤ (((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) := by
      push_cast
      have h1 : (0 : ℝ) ≤ (lam1024 i : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (cholLamScale : ℝ) := by norm_num [cholLamScale]
      nlinarith
    have hδ2_le : (δ i) ^ 2 ≤ (((wp i).n : ℝ) / (OxI.pS : ℝ)) ^ 2 := by
      have hb := hδ_bd i
      have h1 : |δ i| ^ 2 ≤ (((wp i).n : ℝ) / (OxI.pS : ℝ)) ^ 2 := by nlinarith [abs_nonneg (δ i)]
      rwa [sq_abs] at h1
    have hceil := l2_div_le_pCeilDiv (((lam1024 i : Int) * cholLamScale + defI) * (wp i).n * (wp
      i).n) cholTwoPS2 l2_cholTwoPS2_pos_I
    push_cast at hceil
    rw [l2_cholTwoPS2_R] at hceil
    have hdiv := div_le_div_of_nonneg_right hceil (le_of_lt hpS)
    have hrw : (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) / (OxI.pS :
      ℝ)) * (((wp i).n : ℝ) / (OxI.pS : ℝ)) ^ 2 =
        ((((lam1024 i : ℝ) * (cholLamScale : ℝ) + (defI : ℝ)) * ((wp i).n : ℝ) * ((wp i).n : ℝ)) /
          (2 * (OxI.pS : ℝ) * (OxI.pS : ℝ))) / (OxI.pS : ℝ) := by
      push_cast; ring
    have hmul1 : -((1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) / (OxI.pS
      : ℝ)) * (δ i) ^ 2) ≤
        (1 / 2 : ℝ) * ((H i i - cholMR wp L D i i) * (δ i) ^ 2 -
          (∑ j : Fin 6, if j = i then (0 : ℝ) else if cholActive wp j then R_tot i j * (((wp j).n
            : ℝ) / ((wp i).n : ℝ)) else 0) * (δ i) ^ 2) := by
      nlinarith [sq_nonneg (δ i)]
    have hmul2 : (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) / (OxI.pS :
      ℝ)) * (δ i) ^ 2 ≤
        (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) / (OxI.pS : ℝ)) *
          (((wp i).n : ℝ) / (OxI.pS : ℝ)) ^ 2 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale + defI : Int) : ℝ) /
        (OxI.pS : ℝ)) := by
        have := div_nonneg hlam_nn (le_of_lt hpS); linarith
      nlinarith
    linarith

private theorem l2_chol_stepB (wp : Fin 6 → OxI.PInt) (root : OxI.PJet 6)
    (lam1024 : Fin 6 → Nat) (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int)
    (δ : Fin 6 → ℝ) (H : Fin 6 → Fin 6 → ℝ)
    (hδ_bd : ∀ i, |δ i| ≤ ((wp i).n : ℝ) / (OxI.pS : ℝ))
    (hδ0 : ∀ i, cholActive wp i = false → δ i = 0)
    (hH_mem : ∀ i j, pqiMem (pSymE root i j) (H i j)) :
    -(∑ i : Fin 6, (cholCostShCoord wp root lam1024 L D i : ℝ) / (OxI.pS : ℝ)) ≤
      (1 / 2 : ℝ) * ((∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * H i j) -
        ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR wp L D i j) := by
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  have hsplit : ∀ (F : Fin 6 → Fin 6 → ℝ),
      ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * F i j =
        (∑ i : Fin 6, F i i * (δ i) ^ 2) +
        ∑ i : Fin 6, ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * F i j := by
    intro F
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · ring
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [Finset.mem_erase, Finset.mem_filter]
  have hdiff_dbl : (∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * H i j) -
      (∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR wp L D i j) =
      ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * (H i j - cholMR wp L D i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff_dbl, hsplit]
  set rM := cholEntryResidual wp root L D
  have hrM_sym : ∀ i j : Fin 6, rM j i = rM i j := by
    intro i j; dsimp only [rM, cholEntryResidual]
    have hmin : min j.val i.val = min i.val j.val := Nat.min_comm _ _
    have hm1 : (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min j.val i.val && cholActive wp k then a + pFloorDiv (L j k * L i k * D k)
          (OxI.pS : Int) else a) 0 =
        (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min i.val j.val && cholActive wp k then a + pFloorDiv (L i k * L j k * D k)
          (OxI.pS : Int) else a) 0 := by
      congr 1; funext a k; rw [hmin, Int.mul_comm (L j k) (L i k)]
    have hm2 : (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min j.val i.val && cholActive wp k then a + pCeilDiv (L j k * L i k * D k)
          (OxI.pS : Int) else a) 0 =
        (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min i.val j.val && cholActive wp k then a + pCeilDiv (L i k * L j k * D k)
          (OxI.pS : Int) else a) 0 := by
      congr 1; funext a k; rw [hmin, Int.mul_comm (L j k) (L i k)]
    rw [hm1, hm2, l2_cholHMid_comm]
  set R_tot := cholEntryRadius wp root L D
  have hR_sym : ∀ i j, R_tot j i = R_tot i j := fun i j => by
    change (cholHRad root j i : ℝ) / (OxI.pS : ℝ) + (rM j i : ℝ) / (OxI.pS : ℝ) =
      (cholHRad root i j : ℝ) / (OxI.pS : ℝ) + (rM i j : ℝ) / (OxI.pS : ℝ)
    rw [l2_cholHRad_comm, hrM_sym]
  have hE_bd : ∀ i j, i ≠ j → cholActive wp i = true → cholActive wp j = true →
      |H i j - cholMR wp L D i j| ≤ R_tot i j := by
    intro i j _ _ _
    obtain ⟨helo, hehi⟩ := hH_mem i j
    have hrad : |H i j - (cholHMid root i j : ℝ) / (OxI.pS : ℝ)| ≤ (cholHRad root i j : ℝ) / (OxI.pS
      : ℝ) :=
      l2_abs_mid_bound helo hehi
    set p : Fin 6 → Bool := fun k => decide (k.val ≤ min i.val j.val) && cholActive wp k
    set sLo := (List.finRange 6).foldl (fun a k => if p k then a + pFloorDiv (L i k * L j k * D k)
      (OxI.pS : Int) else a) 0
    set sHi := (List.finRange 6).foldl (fun a k => if p k then a + pCeilDiv (L i k * L j k * D k)
      (OxI.pS : Int) else a) 0
    have hM_lo : (sLo : ℝ) / (OxI.pS : ℝ) ≤ cholMR wp L D i j := by
      dsimp only [sLo, cholMR]; rw [l2_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · have hzero : cholLR wp L i k * cholLR wp L j k * cholDR wp D k = 0 := by
          cases hact : cholActive wp k
          · simp [cholDR, hact]
          · have hnot : ¬ k.val ≤ min i.val j.val := by
              simp only [p, hact, Bool.and_true, decide_eq_false_iff_not] at hpk; exact hpk
            by_cases hki : k.val ≤ i.val
            · have hkj : ¬ k.val ≤ j.val := fun hj => hnot (Nat.le_min.mpr ⟨hki, hj⟩)
              simp [cholLR_of_not_le hkj]
            · simp [cholLR_of_not_le hki]
        simp [hzero]
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hpk
        have hki : (decide (k.val ≤ i.val) && cholActive wp k) = true := by
          simp [le_trans hpk.1 (Nat.min_le_left _ _), hpk.2]
        have hkj : (decide (k.val ≤ j.val) && cholActive wp k) = true := by
          simp [le_trans hpk.1 (Nat.min_le_right _ _), hpk.2]
        simp only [cholLR_eq_val hki, cholLR_eq_val hkj, cholDR, hpk.2, ↓reduceIte]
        have hf := l2_pFloorDiv_le (L i k * L j k * D k) (OxI.pS : Int) l2_pS_pos_I
        push_cast at hf
        have hdiv := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (L j k : ℝ) * (D k : ℝ) / (OxI.pS : ℝ)) / (OxI.pS : ℝ) =
            ((L i k : ℝ) / (cholSL : ℝ)) * ((L j k : ℝ) / (cholSL : ℝ)) * ((D k : ℝ) / (OxI.pS : ℝ))
              := by
          rw [← l2_cholSL_sq]; ring
        linarith
    have hM_hi : cholMR wp L D i j ≤ (sHi : ℝ) / (OxI.pS : ℝ) := by
      dsimp only [sHi, cholMR]; rw [l2_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · have hzero : cholLR wp L i k * cholLR wp L j k * cholDR wp D k = 0 := by
          cases hact : cholActive wp k
          · simp [cholDR, hact]
          · have hnot : ¬ k.val ≤ min i.val j.val := by
              simp only [p, hact, Bool.and_true, decide_eq_false_iff_not] at hpk; exact hpk
            by_cases hki : k.val ≤ i.val
            · have hkj : ¬ k.val ≤ j.val := fun hj => hnot (Nat.le_min.mpr ⟨hki, hj⟩)
              simp [cholLR_of_not_le hkj]
            · simp [cholLR_of_not_le hki]
        simp [hzero]
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hpk
        have hki : (decide (k.val ≤ i.val) && cholActive wp k) = true := by
          simp [le_trans hpk.1 (Nat.min_le_left _ _), hpk.2]
        have hkj : (decide (k.val ≤ j.val) && cholActive wp k) = true := by
          simp [le_trans hpk.1 (Nat.min_le_right _ _), hpk.2]
        simp only [cholLR_eq_val hki, cholLR_eq_val hkj, cholDR, hpk.2, ↓reduceIte]
        have hc := l2_div_le_pCeilDiv (L i k * L j k * D k) (OxI.pS : Int) l2_pS_pos_I
        push_cast at hc
        have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (L j k : ℝ) * (D k : ℝ) / (OxI.pS : ℝ)) / (OxI.pS : ℝ) =
            ((L i k : ℝ) / (cholSL : ℝ)) * ((L j k : ℝ) / (cholSL : ℝ)) * ((D k : ℝ) / (OxI.pS : ℝ))
              := by
          rw [← l2_cholSL_sq]; ring
        linarith
    have hrM_bd : |(cholHMid root i j : ℝ) / (OxI.pS : ℝ) - cholMR wp L D i j| ≤ (rM i j : ℝ) /
      (OxI.pS : ℝ) :=
      l2_abs_mid_bound0 hM_lo hM_hi
    have htri := abs_add_le (H i j - (cholHMid root i j : ℝ) / (OxI.pS : ℝ))
      ((cholHMid root i j : ℝ) / (OxI.pS : ℝ) - cholMR wp L D i j)
    have heq : (H i j - (cholHMid root i j : ℝ) / (OxI.pS : ℝ)) +
        ((cholHMid root i j : ℝ) / (OxI.pS : ℝ) - cholMR wp L D i j) = H i j - cholMR wp L D i j :=
          by ring
    rw [heq] at htri
    dsimp only [R_tot, cholEntryRadius]; linarith
  have hoff := l2_offdiag_sym_lb wp δ (fun i j => H i j - cholMR wp L D i j) R_tot hδ0 hR_sym hE_bd
  have hcoordSh := l2_chol_coordLower wp root lam1024 L D δ H hδ_bd hδ0 hH_mem
  have hsumSh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoordSh i)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsumSh
  linarith

private theorem l2_chol_stepC (wp : Fin 6 → OxI.PInt) (D y : Fin 6 → Int) (z : Fin 6 → ℝ)
    (hdPos : ∀ k, cholActive wp k = true → (0 : Int) < D k) :
    -(∑ k : Fin 6, (cholCostQCoord wp D y k : ℝ) / (OxI.pS : ℝ)) ≤
      (∑ k : Fin 6, z k * cholYR wp y k) + (1 / 2 : ℝ) * ∑ k : Fin 6, cholDR wp D k * (z k) ^ 2 :=
        by
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold cholCostQCoord
  cases hk : cholActive wp k
  · simp [cholDR, cholYR, hk]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, cholDR, cholYR, hk]
    have hDk_I : (0 : Int) < D k := hdPos k hk
    have hDk : (0 : ℝ) < (D k : ℝ) := by exact_mod_cast hDk_I
    have h2Dk_I : (0 : Int) < 2 * D k := by omega
    have hDR_pos : (0 : ℝ) < (D k : ℝ) / (OxI.pS : ℝ) := div_pos hDk hpS
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((D k : ℝ) / (OxI.pS : ℝ)) * (z k + ((y k : ℝ) / (D k : ℝ))) ^ 2 :=
      by positivity
    have hcomp : z k * ((y k : ℝ) / (OxI.pS : ℝ)) + (1 / 2 : ℝ) * (((D k : ℝ) / (OxI.pS : ℝ)) * (z
      k) ^ 2) =
        (1 / 2 : ℝ) * ((D k : ℝ) / (OxI.pS : ℝ)) * (z k + ((y k : ℝ) / (D k : ℝ))) ^ 2 -
        ((y k : ℝ) * (y k : ℝ) / (2 * (D k : ℝ))) / (OxI.pS : ℝ) := by
      field_simp [ne_of_gt hDk, ne_of_gt hpS]; ring
    have hceil := l2_div_le_pCeilDiv (y k * y k) (2 * D k) h2Dk_I
    push_cast at hceil
    have hdiv := div_le_div_of_nonneg_right hceil (le_of_lt hpS)
    linarith

/-- **A posteriori Dual-Shifted Cholesky Soundness**: for ANY integer witness `(L, D, y)`,
if `verifyDualCholWitness wp root lam1024 L D y = true`, then `0 < ff x` on the entire box!
Proof uses ONLY `sq_nonneg` completing-the-square + triangle inequality (ZERO matrix theory). -/
theorem verifyDualCholWitness_pos {b : CBox6} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} (_hv : boxValidB b.lo b.hi = true)
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root)
    (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D y : Fin 6 → Int)
    (hok : verifyDualCholWitness (wpOfBox b) root lam1024 L D y = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  set wp := wpOfBox b
  have hpS : (0 : ℝ) < (OxI.pS : ℝ) := l2_pS_pos_R
  unfold verifyDualCholWitness at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i hdPos_not
    have hdPos : ∀ k : Fin 6, cholActive wp k = true → (0 : Int) < D k := by
      intro k hk
      have hall : (List.finRange 6).all (fun k => !cholActive wp k || decide (0 < D k)) = true := by
        cases h : (List.finRange 6).all (fun k => !cholActive wp k || decide (0 < D k))
        · simp [h] at hdPos_not
        · rfl
      have h1 := List.all_eq_true.mp hall k (List.mem_finRange k)
      simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      exact h1
    simp only [decide_eq_true_eq] at hok
    rw [l2_foldl_int_add_eq_sum, l2_foldl_int_add_eq_sum, l2_foldl_int_add_eq_sum] at hok
    have hwp_bound : ∀ x, InBox (boxMidR b) (boxRadR b) x → ∀ i : Fin 6,
        |x i - boxMidR b i| ≤ ((wp i).n : ℝ) / (OxI.pS : ℝ) := fun x hx i =>
      le_trans (hx i) (boxRadR_le_wp b i)
    intro x hxT
    have hx : InBox (boxMidR b) (boxRadR b) x := inBox_iff_tBox_mem.mpr hxT
    obtain ⟨ξ, hξ, hTay⟩ := taylor2_exact hE hx
    set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
    have hδ0 : ∀ i : Fin 6, cholActive wp i = false → δ i = 0 := by
      intro i hi
      unfold cholActive at hi; simp only [decide_eq_false_iff_not, not_lt] at hi
      have hle := hwp_bound x hx i
      have h0 : ((wp i).n : ℝ) / (OxI.pS : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (le_of_lt hpS)
      exact abs_eq_zero.mp (le_antisymm (le_trans hle h0) (abs_nonneg _))
    set z : Fin 6 → ℝ := fun k => ∑ i : Fin 6, δ i * cholLR wp L i k
    have hlin_id : ∑ i : Fin 6, δ i * (∑ k : Fin 6, cholLR wp L i k * cholYR wp y k) =
        ∑ k : Fin 6, z k * cholYR wp y k := by
      calc ∑ i : Fin 6, δ i * (∑ k : Fin 6, cholLR wp L i k * cholYR wp y k)
          = ∑ i : Fin 6, ∑ k : Fin 6, (δ i * cholLR wp L i k) * cholYR wp y k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin 6, ∑ i : Fin 6, (δ i * cholLR wp L i k) * cholYR wp y k := Finset.sum_comm
        _ = ∑ k : Fin 6, z k * cholYR wp y k := by
            refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.sum_mul]
    have hquad_id : ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR wp L D i j =
        ∑ k : Fin 6, cholDR wp D k * (z k) ^ 2 := by
      calc ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR wp L D i j
          = ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, cholDR wp D k * ((δ i * cholLR wp L i k) * (δ j *
            cholLR wp L j k)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [cholMR, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin 6, ∑ k : Fin 6, ∑ j : Fin 6, cholDR wp D k * ((δ i * cholLR wp L i k) * (δ j *
          cholLR wp L j k)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, cholDR wp D k * ((δ i * cholLR wp L i k) * (δ j *
          cholLR wp L j k)) :=
            Finset.sum_comm
        _ = ∑ k : Fin 6, cholDR wp D k * (z k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [z, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hA := l2_chol_stepA wp root L y δ (fun i => hE.g (boxMidR b) i) (hwp_bound x hx) hδ0 hE.hgc
    have hB := l2_chol_stepB wp root lam1024 L D δ (fun i j => hE.h ξ i j) (hwp_bound x hx) hδ0
      (fun i j => by rw [l2_pSymE_eq_eL]; exact hE.hh ξ hξ i j)
    have hC := l2_chol_stepC wp D y z hdPos
    have hokR : (∑ i : Fin 6, (cholCostLinCoord wp root L y i : ℝ) / (OxI.pS : ℝ)) +
        (∑ i : Fin 6, (cholCostShCoord wp root lam1024 L D i : ℝ) / (OxI.pS : ℝ)) +
        (∑ i : Fin 6, (cholCostQCoord wp D y i : ℝ) / (OxI.pS : ℝ)) < ((root.v.lo.n : ℝ) / (OxI.pS :
          ℝ)) := by
      rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div,
          ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_add, ← Int.cast_add]
      exact div_lt_div_of_pos_right (by exact_mod_cast hok) hpS
    have hv_lo : ((root.v.lo.n : ℝ) / (OxI.pS : ℝ)) ≤ ff (boxMidR b) := hE.hval.1
    rw [hlin_id] at hA
    rw [hquad_id] at hB
    change ff x = ff (boxMidR b) + (∑ i, δ i * hE.g (boxMidR b) i) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * hE.h ξ i j at hTay
    linarith

/-- **Soundness of `pCheckDualChol`**: 3-line corollary of `verifyDualCholWitness_pos`! -/
theorem pCheckDualChol_pos {b : CBox6} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} (hv : boxValidB b.lo b.hi = true)
    (hE : JetEncl96 (boxMidR b) (boxRadR b) ff root)
    (lam1024 : Fin 6 → Nat)
    (hok : pCheckDualChol (wpOfBox b) root lam1024 = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  unfold pCheckDualChol at hok
  cases hw : computeDualCholWitness (wpOfBox b) root lam1024 with
  | none => rw [hw] at hok; cases hok
  | some w =>
      rw [hw] at hok
      exact verifyDualCholWitness_pos hv hE lam1024 w.getL w.getD w.getY hok

/-! ## 3. Affine Guard Soundness -/

/-- Real value of an affine pruning guard `c0 + ∑ cy_i * x_i`. -/
noncomputable def guardVal (g : LpGuard) (x : Fin 6 → ℝ) : ℝ :=
  (qrToQ g.c0 : ℝ) + ∑ i : Fin 6, (qrToQ (g.cy i) : ℝ) * x i

/-- Active predicate for an optional linear guard (`guardVal g x ≤ 0`). -/
def guardActive (og : Option LpGuard) (x : Fin 6 → ℝ) : Prop :=
  match og with
  | none => True
  | some g => guardVal g x ≤ 0

private theorem qr_add_toR (a b : OxI.QR) :
    (qrToQ (a.add b) : ℝ) = (qrToQ a : ℝ) + (qrToQ b : ℝ) := by
  have h : qrToQ (a.add b) = qrToQ a + qrToQ b := qrVal_add a b
  rw [h]; push_cast; rfl

private theorem qr_mul_toR (a b : OxI.QR) :
    (qrToQ (a.mul b) : ℝ) = (qrToQ a : ℝ) * (qrToQ b : ℝ) := by
  have h : qrToQ (a.mul b) = qrToQ a * qrToQ b := qrVal_mul a b
  rw [h]; push_cast; rfl

private theorem qr_zero_toR : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
  simp only [qrToQ_def]; norm_num

private theorem guardInterval_mem (g : LpGuard) (b : CBox6) (x : Fin 6 → ℝ) (hx : (tBox b).mem x) :
    (qrToQ (guardInterval g b).1 : ℝ) ≤ guardVal g x ∧
    guardVal g x ≤ (qrToQ (guardInterval g b).2 : ℝ) := by
  have hgen : ∀ (l : List (Fin 6)) (init : OxI.QR × OxI.QR),
      (qrToQ (l.foldl (fun (acc : OxI.QR × OxI.QR) (i : Fin 6) =>
        let c := g.cy i
        if 0 < c.n then (acc.1.add (c.mul (b.lo i)), acc.2.add (c.mul (b.hi i)))
        else if c.n < 0 then (acc.1.add (c.mul (b.hi i)), acc.2.add (c.mul (b.lo i)))
        else acc) init).1 : ℝ) ≤
        (qrToQ init.1 : ℝ) + (l.map (fun i => (qrToQ (g.cy i) : ℝ) * x i)).sum ∧
      (qrToQ init.2 : ℝ) + (l.map (fun i => (qrToQ (g.cy i) : ℝ) * x i)).sum ≤
        (qrToQ (l.foldl (fun (acc : OxI.QR × OxI.QR) (i : Fin 6) =>
          let c := g.cy i
          if 0 < c.n then (acc.1.add (c.mul (b.lo i)), acc.2.add (c.mul (b.hi i)))
          else if c.n < 0 then (acc.1.add (c.mul (b.hi i)), acc.2.add (c.mul (b.lo i)))
          else acc) init).2 : ℝ) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons i rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
      have hpos_d : (0 : ℝ) < (((g.cy i).d : ℝ) + 1) := by positivity
      have hcyR : (qrToQ (g.cy i) : ℝ) = ((g.cy i).n : ℝ) / (((g.cy i).d : ℝ) + 1) := by
        simp only [qrToQ_def]; push_cast; rfl
      by_cases hp : 0 < (g.cy i).n
      · simp only [hp, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih (init.1.add ((g.cy i).mul (b.lo i)), init.2.add ((g.cy i).mul (b.hi
          i)))
        rw [qr_add_toR, qr_mul_toR] at h1 h2
        have hcy_pos : 0 < (qrToQ (g.cy i) : ℝ) := by
          rw [hcyR]; exact div_pos (by exact_mod_cast hp) hpos_d
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [hp, ↓reduceIte]
        by_cases hn : (g.cy i).n < 0
        · simp only [hn, ↓reduceIte]
          obtain ⟨h1, h2⟩ := ih (init.1.add ((g.cy i).mul (b.hi i)), init.2.add ((g.cy i).mul (b.lo
            i)))
          rw [qr_add_toR, qr_mul_toR] at h1 h2
          have hcy_neg : (qrToQ (g.cy i) : ℝ) < 0 := by
            rw [hcyR]; exact div_neg_of_neg_of_pos (by exact_mod_cast hn) hpos_d
          exact ⟨by nlinarith, by nlinarith⟩
        · simp only [hn, ↓reduceIte]
          have hz : (g.cy i).n = 0 := by omega
          have hcy0 : (qrToQ (g.cy i) : ℝ) = 0 := by rw [hcyR, hz]; simp
          obtain ⟨h1, h2⟩ := ih init
          exact ⟨by linarith [show (qrToQ (g.cy i) : ℝ) * x i = 0 by simp [hcy0]],
                 by linarith [show (qrToQ (g.cy i) : ℝ) * x i = 0 by simp [hcy0]]⟩
  obtain ⟨h1, h2⟩ := hgen (List.finRange 6) (g.c0, g.c0)
  rw [← Fin.sum_univ_def] at h1 h2
  exact ⟨h1, h2⟩

theorem guardPrunedB_sound (g : LpGuard) (b : CBox6) (x : Fin 6 → ℝ)
    (hx : (tBox b).mem x) (hpr : guardPrunedB g b = true) :
    0 < guardVal g x := by
  have hlt : (qrToQ ⟨0, 0⟩ : ℝ) < (qrToQ (guardInterval g b).1 : ℝ) := by
    exact_mod_cast (qrVal_lt _ _).mp hpr
  rw [qr_zero_toR] at hlt
  linarith [(guardInterval_mem g b x hx).1]

theorem guardActiveB_sound (g : LpGuard) (b : CBox6) (x : Fin 6 → ℝ)
    (hx : (tBox b).mem x) (hact : guardActiveB g b = true) :
    guardVal g x ≤ 0 := by
  have hle : (qrToQ (guardInterval g b).2 : ℝ) ≤ (qrToQ ⟨0, 0⟩ : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp hact
  rw [qr_zero_toR] at hle
  linarith [(guardInterval_mem g b x hx).2]

private theorem guardVal_update (g : LpGuard) (x : Fin 6 → ℝ) (d : Fin 6) (v : ℝ) :
    guardVal g (Function.update x d v) =
      guardVal g x + (qrToQ (g.cy d) : ℝ) * (v - x d) := by
  unfold guardVal
  have hdiff : (∑ i : Fin 6, (qrToQ (g.cy i) : ℝ) * Function.update x d v i) -
      (∑ i : Fin 6, (qrToQ (g.cy i) : ℝ) * x i) = (qrToQ (g.cy d) : ℝ) * (v - x d) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single d]
    · simp [Function.update_self]; ring
    · intro i _ hid; simp [Function.update_of_ne hid]
    · intro h; exact absurd (Finset.mem_univ d) h
  linarith

private theorem update_endpoint_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (dim : Fin 6) (toHi : Bool) :
    (tBox b).mem (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim)
      : ℝ))) := by
  intro i
  by_cases h : i = dim
  · subst h
    have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
      exact ⟨le_rfl, le_trans hxi.1 hxi.2⟩
    · simp only [↓reduceIte, Function.update_self]
      exact ⟨le_trans hxi.1 hxi.2, le_rfl⟩
  · simp only [Function.update_of_ne h]; exact hx i

theorem guardMonoSafeB_sound (og : Option LpGuard) (b : CBox6) (dim : Fin 6) (toHi : Bool)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hact : guardActive og x)
    (hsafe : guardMonoSafeB og b dim toHi = true) :
    guardActive og (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo
      dim) : ℝ))) := by
  cases og with
  | none => trivial
  | some g =>
    simp only [guardMonoSafeB, Bool.or_eq_true] at hsafe
    simp only [guardActive] at hact ⊢
    rcases hsafe with hga | hsign
    · exact guardActiveB_sound g b _ (update_endpoint_mem hx dim toHi) hga
    · rw [guardVal_update]
      have hxi : (qrToQ (b.lo dim) : ℝ) ≤ x dim ∧ x dim ≤ (qrToQ (b.hi dim) : ℝ) := hx dim
      have hpos_d : (0 : ℝ) < (((g.cy dim).d : ℝ) + 1) := by positivity
      have hcyR : (qrToQ (g.cy dim) : ℝ) = ((g.cy dim).n : ℝ) / (((g.cy dim).d : ℝ) + 1) := by
        simp only [qrToQ_def]; push_cast; rfl
      cases toHi
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢
        have hcy_nn : 0 ≤ (qrToQ (g.cy dim) : ℝ) := by
          rw [hcyR]; exact div_nonneg (by exact_mod_cast hsign) (le_of_lt hpos_d)
        nlinarith
      · simp only [↓reduceIte, decide_eq_true_eq] at hsign ⊢
        have hcy_np : (qrToQ (g.cy dim) : ℝ) ≤ 0 := by
          rw [hcyR]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsign) (le_of_lt
            hpos_d)
        nlinarith

theorem guardConcSafeB_sound (og : Option LpGuard) (b : CBox6) (dim : Fin 6) (toHi : Bool)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hact : guardActive og x)
    (hsafe : guardConcSafeB og b dim = true) :
    guardActive og (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo
      dim) : ℝ))) := by
  cases og with
  | none => trivial
  | some g =>
    simp only [guardConcSafeB, Bool.or_eq_true] at hsafe
    simp only [guardActive] at hact ⊢
    rcases hsafe with hga | hzero
    · exact guardActiveB_sound g b _ (update_endpoint_mem hx dim toHi) hga
    · rw [guardVal_update]
      have hz : (g.cy dim).n = 0 := by simpa using hzero
      have hcy0 : (qrToQ (g.cy dim) : ℝ) = 0 := by
        simp only [qrToQ_def]; rw [hz]; simp
      simp [hcy0, hact]

/-! ## 4. Master Recursive `checkLpTreeL2Plus_sound` -/

private theorem checkLpLeafL2Plus_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (root cur : CBox6) (leaf : LpTreeL2Plus)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkLpLeafL2Plus mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  intro x hx
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp,
            OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨hE⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pSlackOk_pos hv hE hchk x hx
        rw [← hff x (hsub x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | quad tags sqrts =>
    unfold checkLpLeafL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp,
            OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨hE⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckQuadCert_pos hv hE hchk x hx
        rw [← hff x (hsub x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | dualChol tags sqrts lam =>
    unfold checkLpLeafL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp,
            OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨hE⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckDualChol_pos hv hE lam hchk x hx
        rw [← hff x (hsub x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
    guardPrune =>
    simp [checkLpLeafL2Plus] at hchk

private theorem l2_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact
    ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem l2_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi :
  Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i
  have hxi := hx i
  dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle : (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · simp only [↓reduceIte] at hxi; exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem l2_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1
  rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem l2_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1
  rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

private theorem checkLpConcaveSplit_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → ff x = F x)))
    {dim : Fin 6} {tags : ℕ} {sqrts : List OxI.QR} {loChild hiChild : LpTreeL2Plus}
    (ihLo : ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeL2Plus mkDags guard symPairs cur loChild = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x)
    (ihHi : ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeL2Plus mkDags guard symPairs cur hiChild = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x) :
    ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeL2Plus mkDags guard symPairs cur
        (.concaveSplit dim tags sqrts loChild hiChild) = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  intro symPairs cur hsub hchk x hx hsym hact
  unfold checkLpTreeL2Plus at hchk
  cases mkDags with
  | nil => cases hchk
  | cons mk rest =>
    cases rest with
    | cons _ _ => cases hchk
    | nil =>
      dsimp only at hchk
      split at hchk
      · rename_i hstep
        rw [Bool.and_eq_true] at hstep hchk
        obtain ⟨hgsafe, hcstep⟩ := hstep
        obtain ⟨hchkLo, hchkHi⟩ := hchk
        cases Fs with
        | nil => simp at hlen
        | cons F restF =>
          cases restF with
          | cons _ _ => simp at hlen
          | nil =>
            obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
            unfold checkConcaveStep at hcstep
            split at hcstep
            · rename_i hv
              cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mk tags sqrts)) with
              | none => simp [hr] at hcstep
              | some r =>
                simp only [hr] at hcstep
                have hne : mk tags sqrts ≠ [] := by
                  intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp,
                    OxCompact.SymK2.pFuseNodesSymK2S] at hr
                obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                obtain ⟨hE⟩ := pEvalRoot_sound hv (hvoc tags sqrts) hfold hr
                have hmin := pCheckConcave_sound hv hE dim hcstep x hx
                set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                have hxLo : (tBox (boxPinFace cur dim false)).mem xLo := l2_boxPinFace_mem hx dim
                  false
                have hxHi : (tBox (boxPinFace cur dim true)).mem xHi := l2_boxPinFace_mem hx dim
                  true
                have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (l2_boxPinFace_sub hv dim false y hy)
                have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (l2_boxPinFace_sub hv dim true y hy)
                have hactLo : guardActive guard xLo := guardConcSafeB_sound guard cur dim false x
                  hx hact hgsafe
                have hactHi : guardActive guard xHi := guardConcSafeB_sound guard cur dim true x
                  hx hact hgsafe
                obtain ⟨FLo, hFLoMem, hFLoPos⟩ := ihLo (symPairs.filter (fun p => p.2 != dim))
                  (boxPinFace cur dim false) hsubLo hchkLo xLo hxLo (l2_symPairs_update_lo hsym
                    dim (hx dim).1) hactLo
                obtain ⟨FHi, hFHiMem, hFHiPos⟩ := ihHi (symPairs.filter (fun p => p.1 != dim))
                  (boxPinFace cur dim true) hsubHi hchkHi xHi hxHi (l2_symPairs_update_hi hsym dim
                    (hx dim).2) hactHi
                simp only [List.mem_singleton] at hFLoMem hFHiMem
                subst hFLoMem; subst hFHiMem
                have h1 := hff xLo (hsubLo xLo hxLo); have h2 := hff xHi (hsubHi xHi hxHi); have
                  h3 := hff x (hsub x hx)
                have hltmin : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
                exact ⟨FHi, List.mem_singleton.mpr rfl, by linarith⟩
            · cases hcstep
      · cases hchk

/-- **Master Multi-DAG L2+ Cover Tree Soundness**:
If `checkLpTreeL2Plus mkDags guard symPairs cur tree = true`, then for EVERY `x ∈ cur`
satisfying `symPairs` and `guardActive guard x`, at least one `F ∈ Fs` satisfies `0 < F x`. -/
theorem checkLpTreeL2Plus_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → ff x = F x))) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeL2Plus mkDags guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
      mkDags[idx]? = some mk → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx mk hmk
    have hlt : idx < mkDags.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
    have hltF : idx < Fs.length := by omega
    refine ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeL2Plus at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafL2Plus_sound mk F root cur _ hvoc hev hsub hchk x hx⟩
  | quad tags sqrts =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeL2Plus at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafL2Plus_sound mk F root cur _ hvoc hev hsub hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeL2Plus at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafL2Plus_sound mk F root cur _ hvoc hev hsub hchk x hx⟩
  | disj dagIdx leaf _ =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeL2Plus at hchk
    cases hmk : mkDags[dagIdx]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
      obtain ⟨hvoc, hev⟩ := hspec dagIdx mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafL2Plus_sound mk F root cur leaf hvoc hev hsub hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym hact
    unfold checkLpTreeL2Plus at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hlo_c
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitLeft, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := by
        intro i; unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL hchkL x hxL hsym hact
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitRight, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := by
        intro i; unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR hchkR x hxR hsym hact
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub hchk x hx hsym hact
    unfold checkLpTreeL2Plus at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        dsimp only at hchk
        split at hchk
        · rename_i hstep
          rw [Bool.and_eq_true] at hstep
          obtain ⟨hgsafe, hmstep⟩ := hstep
          cases Fs with
          | nil => simp at hlen
          | cons F restF =>
            cases restF with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
              unfold checkMonoStep at hmstep
              split at hmstep
              · rename_i hv
                cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mk tags sqrts)) with
                | none => simp [hr] at hmstep
                | some r =>
                  simp only [hr] at hmstep
                  have hne : mk tags sqrts ≠ [] := by
                    intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp,
                      OxCompact.SymK2.pFuseNodesSymK2S] at hr
                  obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                  obtain ⟨hE⟩ := pEvalRoot_sound hv (hvoc tags sqrts) hfold hr
                  have hle := pCheckMonoDir_sound hv hE dim toHi hmstep x hx
                  set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ
                    (cur.lo dim) : ℝ))
                  have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := l2_boxPinFace_mem hx dim
                    toHi
                  have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (l2_boxPinFace_sub hv dim toHi y hy)
                  set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
                  have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
                    cases toHi
                    · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact
                      l2_symPairs_update_lo hsym dim (hx dim).1
                    · simp only [nsp, ↓reduceIte] at x' ⊢; exact l2_symPairs_update_hi hsym dim (hx
                      dim).2
                  have hact' : guardActive guard x' := guardMonoSafeB_sound guard cur dim toHi x hx
                    hact hgsafe
                  obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' hchk x' hx'
                    hsym' hact'
                  simp only [List.mem_singleton] at hF'mem; subst hF'mem
                  have h1 := hff x' (hsub' x' hx'); have h2 := hff x (hsub x hx)
                  exact ⟨F', List.mem_singleton.mpr rfl, by linarith⟩
              · cases hmstep
        · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    exact checkLpConcaveSplit_sound mkDags Fs guard root hlen hspec ihLo ihHi
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym _
    unfold checkLpTreeL2Plus at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (qrVal_lt _ _).mp hlt
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ hchk x hx _ hact
    unfold checkLpTreeL2Plus at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hact
      linarith

/-- Single-DAG convenience corollary of `checkLpTreeL2Plus_sound`. -/
theorem checkLpTreeL2Plus_single_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (guard : Option LpGuard) (root : CBox6)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkNodes] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x := by
  intro x hx hsym hact
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (G : (Fin 6 → ℝ) → ℝ),
      [mkNodes][idx]? = some mk → [F][idx]? = some G →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ y, (tBox root).mem y → ff y = G y)) := by
    intro idx mk G h1 h2
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1
      subst h2
      exact ⟨hvocab, heval⟩
    | succ k => simp at h1
  obtain ⟨G, hGmem, hGpos⟩ :=
    checkLpTreeL2Plus_sound [mkNodes] [F] guard root rfl hspec tree symPairs root (fun _ h => h)
      hchk x hx hsym hact
  simp only [List.mem_singleton] at hGmem; subst hGmem; exact hGpos

end Kepler.Nli.Engines.LpCompact
