/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreDualCholEq

/-!
# Flat Core Sound

Kepler.Nli.Engines.LpCompact.FlatCoreSound — Mathlib-side Soundness for `LpCompact.FlatCore`.

Re-exports `Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase` (`fqiMem`, `ActiveEncl`, 2^-56
arithmetic, box-inflation bounds, and `activeEncl_*` step lemmas) and proves
`pRuleFlat56_sound`, `pEvalRootFlat56_sound`, all 5 leaf/step evaluators (`K2T`, `QuadCert`,
`DualChol`, `MonoPin`, `ConcaveSplit`), and `checkLpTreeFlat56_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt qrMid_toQ qrRad_toQ FoldI
  atanPolyQ atanCoefQ atanPolyQ_cast atanPoly10_le_arctan arctan_le_atanPoly9
  pqiMem pqiMem_pPi2 pqiMem_pPi4 pi_bounds_real sol0_bounds_real)
open Kepler.Nli.Engines.OxCompact.Partial2
open FlatCoreSoundAux
open Filter
open scoped Topology


/-- Tag-7 real-number literal table matching `evalLpFun` / `lpLit7S56`. -/
noncomputable def lpEvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2)
  | 1 => some (fun _ => Real.pi / 4)
  | 2 => some (fun _ => Real.pi)
  | 3 => some (fun _ => sol0)
  | 4 => some (fun _ => const1)
  | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
  | 6 => some (fun _ => Real.sqrt 8)
  | _ => none

theorem foldI_evalLpFunI_eq_foldV2 :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI nodes acc = V2Sound.foldV2 lpEvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hstep : evalLpFunI acc nd = V2Sound.evalV2Fun lpEvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 8 | 9 | 10 | _ + 12 => rfl
      simp only [FoldI, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun lpEvalLit7V2 acc nd with
      | none => rfl
      | some f => exact foldI_evalLpFunI_eq_foldV2 rest (f :: acc)

private theorem pS56_eq_pSNat56_R : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem fqiMem_of_siMem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) : fqiMem (siToFQI I) v :=
  by
  have h1 := V2Sound.siMem_iff_fqi.mp h
  unfold fqiMem; rw [pS56_eq_pSNat56_R]; exact h1

private theorem siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) :
    V2Sound.siMem (.pos lo hi) v := by
  unfold fqiMem at h; rw [pS56_eq_pSNat56_R] at h
  simpa [V2Sound.siMem] using h

theorem lpLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : lpLit7S56 nd = some R) (hF : lpEvalLit7V2 nd = some fr) :
    V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold lpLit7S56 at hR; unfold lpEvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fPi_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fSol0_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fConst1_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fRhoSlope_mem)
  | 6 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact
    V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fSqrt8_mem)
  | _ + 7 => cases hR

private theorem boxMemV2_iff_tBox (b : CBox6) (x : Fin 6 → ℝ) :
    V2Sound.boxMemV2 b x ↔ (tBox b).mem x := Iff.rfl

private theorem sActiveEncl_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (h : V2Sound.SActiveEncl (flatBox56ToSBox (mkFlatBox56 b)) b ff X) :
    ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := fun x hx => h.diff2 x hx
  v_mem := by rw [V2Sound.sJetToFlatJet6_v]; exact fqiMem_of_siMem h.v_mem
  g_mem := fun i hi => by
    have hi' : (flatBox56ToSBox (mkFlatBox56 b)).a.get i = true := by fin_cases i <;> exact hi
    rw [V2Sound.sJetToFlatJet6_getG]; exact fqiMem_of_siMem (h.g_mem i hi')
  e_mem := fun i j hi hj ξ hξ => by
    have hi' : (flatBox56ToSBox (mkFlatBox56 b)).a.get i = true := by fin_cases i <;> exact hi
    have hj' : (flatBox56ToSBox (mkFlatBox56 b)).a.get j = true := by fin_cases j <;> exact hj
    rw [V2Sound.sJetToFlatJet6_getE]; exact fqiMem_of_siMem (h.e_mem i j hi' hj' ξ hξ)
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

theorem sActiveEncl_mkSBox56_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (hv : boxValidB b.lo b.hi = true)
    (h : V2Sound.SActiveEncl (mkSBox56 b) b ff X) :
    ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := fun x hx => h.diff2 x hx
  v_mem := by rw [V2Sound.sJetToFlatJet6_v]; exact fqiMem_of_siMem h.v_mem
  g_mem := fun i hi => by
    have hm := mkSBox56_matches_mkFlatBox56 hv
    have hi' : (mkSBox56 b).a.get i = true := by
      fin_cases i
      · exact hm.a0.trans hi
      · exact hm.a1.trans hi
      · exact hm.a2.trans hi
      · exact hm.a3.trans hi
      · exact hm.a4.trans hi
      · exact hm.a5.trans hi
    rw [V2Sound.sJetToFlatJet6_getG]; exact fqiMem_of_siMem (h.g_mem i hi')
  e_mem := fun i j hi hj ξ hξ => by
    have hm := mkSBox56_matches_mkFlatBox56 hv
    have hact : ∀ k : Fin 6, (mkFlatBox56 b).getA k = true → (mkSBox56 b).a.get k = true := by
      intro k hk; fin_cases k
      · exact hm.a0.trans hk
      · exact hm.a1.trans hk
      · exact hm.a2.trans hk
      · exact hm.a3.trans hk
      · exact hm.a4.trans hk
      · exact hm.a5.trans hk
    rw [V2Sound.sJetToFlatJet6_getE]; exact fqiMem_of_siMem (h.e_mem i j (hact i hi) (hact j hj) ξ
      hξ)
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

theorem pEvalRootFlat56_ne_nil {box : FlatBox56} {nodes : List (OxI.NNode 6)} {root : FlatJet6}
    (hr : pEvalRootFlat56 box nodes = some root) : nodes ≠ [] := by
  unfold pEvalRootFlat56 at hr
  cases h : sEvalRoot56 false lpLit7S56 (flatBox56ToSBox box) nodes with
  | none => rw [h] at hr; cases hr
  | some sroot => exact V2Sound.sEvalRoot56_ne_nil h

/-- **Master `Flat56` Root Evaluator Soundness**: if `pEvalRootFlat56` returns `some root`
on a valid box, then `ActiveEncl b ff root` holds for the exact real function `ff`! -/
theorem pEvalRootFlat56_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : FlatJet6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hfoldF : FoldI evalLpFunI nodes [] = some (ff :: fs))
    (heval : pEvalRootFlat56 (mkFlatBox56 b) nodes = some root) :
    ActiveEncl b ff root := by
  unfold pEvalRootFlat56 at heval
  cases hs : sEvalRoot56 false lpLit7S56 (flatBox56ToSBox (mkFlatBox56 b)) nodes with
  | none => rw [hs] at heval; cases heval
  | some sroot =>
    rw [hs] at heval; injection heval with hr; subst hr
    rw [foldI_evalLpFunI_eq_foldV2] at hfoldF
    exact sActiveEncl_to_activeEncl
      (V2Sound.sEvalRoot56_sound (V2Sound.flatBox56ToSBox_ok hv) lpLit7S56_sound hfoldF hs)

/-! ## 5. Soundness of Leaf Evaluators (`K2T`, `QuadCert`, `DualChol`) at `2^56` -/

/-- Soundness of Evaluator 1: `pSlackOk56` (3-line corollary of `fVB56_mem`). -/
theorem pSlackOk56_pos {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (hok : pSlackOk56 (mkFlatBox56 b) root = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  intro x hx
  unfold pSlackOk56 at hok
  simp only [decide_eq_true_eq] at hok
  have hvb := (fVB56_mem hv h hx).1
  unfold fVB56 at hvb
  cases hc : root.isConst
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hvb
    have hpos : (0 : ℝ) < ((root.v.lo - fInfl56 (mkFlatBox56 b) root : Int) : ℝ) / (pS56 : ℝ) :=
      div_pos (by exact_mod_cast Int.sub_pos.mpr hok) f56_pS_pos_R
    linarith
  · simp only [hc, ↓reduceIte] at hvb
    have hinf0 : fInfl56 (mkFlatBox56 b) root = 0 := by unfold fInfl56; simp [hc]
    rw [hinf0] at hok
    have hpos : (0 : ℝ) < (root.v.lo : ℝ) / (pS56 : ℝ) :=
      div_pos (by exact_mod_cast hok) f56_pS_pos_R
    linarith

private theorem f56_foldl_int_add_eq_sum {n : Nat} (f : Fin n → Int) :
    (List.finRange n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have hgen : ∀ (l : List (Fin n)) (init : Int),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hgen, zero_add, Fin.sum_univ_def]

private theorem f56_foldl_int_ite {n : Nat} (p : Fin n → Bool) (f : Fin n → Int) :
    (List.finRange n).foldl (fun acc i => if p i then acc + f i else acc) 0 =
      ∑ i : Fin n, if p i then f i else 0 := by
  rw [← f56_foldl_int_add_eq_sum]; congr 1; funext acc i; cases p i <;> simp

private theorem f56_weighted_amgm {wi wj di dj : ℝ} (hwi : 0 < wi) (hwj : 0 < wj) :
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

private theorem f56_offdiag_sym_lb (box : FlatBox56) (δ : Fin 6 → ℝ)
    (E R : Fin 6 → Fin 6 → ℝ)
    (hactW : ∀ i, box.getA i = true → 0 < box.getW i)
    (hδ0 : ∀ i, box.getA i = false → δ i = 0)
    (hR_sym : ∀ i j, R j i = R i j)
    (hE_bd : ∀ i j, i ≠ j → box.getA i = true → box.getA j = true → |E i j| ≤ R i j) :
    -(∑ i : Fin 6, (if box.getA i then
        (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R i j * ((box.getW j : ℝ) /
          (box.getW i : ℝ)) else 0)
        * (δ i) ^ 2 else 0)) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * E i j := by
  set A : Fin 6 → Fin 6 → ℝ := fun i j =>
    if j = i then 0 else if box.getA i && box.getA j then
      R i j * ((box.getW j : ℝ) / (box.getW i : ℝ)) * (δ i) ^ 2
    else 0
  have hsumA : ∑ i : Fin 6, ∑ j : Fin 6, A i j =
      ∑ i : Fin 6, (if box.getA i then
        (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R i j * ((box.getW j : ℝ) /
          (box.getW i : ℝ)) else 0)
        * (δ i) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hi : box.getA i
    · simp [A, hi]
    · simp only [↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [A, hji]
      · cases hj : box.getA j <;> simp [A, hji, hi, hj]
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
    cases hi : box.getA i
    · simp [A, hi, hδ0 i hi]
    · cases hj : box.getA j
      · simp [A, hj, hδ0 j hj]
      · simp only [A, hji, hij, hi, hj, Bool.and_self, ↓reduceIte]
        rw [hR_sym i j]
        have hwi : (0 : ℝ) < (box.getW i : ℝ) := by exact_mod_cast hactW i hi
        have hwj : (0 : ℝ) < (box.getW j : ℝ) := by exact_mod_cast hactW j hj
        have hRnn : 0 ≤ R i j := le_trans (abs_nonneg _) (hE_bd i j hij hi hj)
        have hamgm := f56_weighted_amgm (di := δ i) (dj := δ j) hwi hwj
        have habs : |δ i * δ j * E i j| ≤ R i j * (|δ i| * |δ j|) := by
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_left (hE_bd i j hij hi hj) (mul_nonneg (abs_nonneg (δ i))
            (abs_nonneg (δ j)))
          linarith
        have hneg := (abs_le.mp habs).1
        nlinarith

/-- Soundness of Evaluator 2: `pCheckQuadCert56`. -/
theorem pCheckQuadCert56_pos {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (hok : pCheckQuadCert56 (mkFlatBox56 b) root = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  set box := mkFlatBox56 b
  have hpS := f56_pS_pos_R
  have hactW : ∀ i, box.getA i = true → 0 < box.getW i := fun i hi => by
    rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
  intro x hx
  obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point (D := {y | (tBox b).mem y}) (boxMidR_mem hv)
    (fun y hy t ht => tBox_convex b y hy hv t ht) h.diff2 hx
  set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
  have hδ0 : ∀ i, box.getA i = false → δ i = 0 := fun i hi => flatBox_inactive_delta_zero hv hx hi
  set R : Fin 6 → Fin 6 → ℝ := fun i j => (fIabs (root.getE i j) : ℝ) / (pS56 : ℝ)
  have hR_sym : ∀ i j, R j i = R i j := fun i j => by simp only [R, flatJet_getE_comm]
  have hE_bd : ∀ i j, i ≠ j → box.getA i = true → box.getA j = true → |partial2 j i ff ξ| ≤ R i j :=
    fun i j _ hi hj => fqiMem_iabs (h.e_mem i j hi hj ξ hξ)
  have hoff := f56_offdiag_sym_lb box δ (fun i j => partial2 j i ff ξ) R hactW hδ0 hR_sym hE_bd
  set offR : Fin 6 → ℝ := fun i =>
    if box.getA i then ∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R i j * ((box.getW
      j : ℝ) / (box.getW i : ℝ)) else 0 else 0
  have hsplit : ∀ i : Fin 6,
      ∑ j : Fin 6, δ i * δ j * partial2 j i ff ξ =
        (δ i) ^ 2 * partial2 i i ff ξ + ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * partial2
          j i ff ξ := by
    intro i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1; · ring
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [Finset.mem_erase, Finset.mem_filter]
  have hquad_lb : ∑ i : Fin 6, (if box.getA i then (((root.getE i i).lo : ℝ) / (pS56 : ℝ) - offR i)
    * (δ i) ^ 2 else 0) ≤
      ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * partial2 j i ff ξ := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin 6, (if box.getA i then ((root.getE i i).lo : ℝ) / (pS56 : ℝ) * (δ i) ^ 2
      else 0) ≤
        ∑ i : Fin 6, (δ i) ^ 2 * partial2 i i ff ξ := by
      refine Finset.sum_le_sum fun i _ => ?_
      cases hi : box.getA i
      · simp [hδ0 i hi]
      · simp only [↓reduceIte]
        have hlo := (h.e_mem i i hi hi ξ hξ).1
        nlinarith [sq_nonneg (δ i)]
    have hsub : ∑ i : Fin 6, (if box.getA i then (((root.getE i i).lo : ℝ) / (pS56 : ℝ) - offR i) *
      (δ i) ^ 2 else 0) =
        (∑ i : Fin 6, if box.getA i then ((root.getE i i).lo : ℝ) / (pS56 : ℝ) * (δ i) ^ 2 else 0) -
        (∑ i : Fin 6, if box.getA i then offR i * (δ i) ^ 2 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases box.getA i
      · simp
      · simp
        ring
    have hoff_eq : ∑ i : Fin 6, (if box.getA i then offR i * (δ i) ^ 2 else 0) =
        ∑ i : Fin 6, (if box.getA i then
          (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R i j * ((box.getW j : ℝ) /
            (box.getW i : ℝ)) else 0) * (δ i) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => by cases hi : box.getA i <;> simp [offR, hi]
    linarith
  have hcoord : ∀ i : Fin 6,
      -((pQuadCostCoord56 box root i : ℝ) / (pS56 : ℝ)) ≤
        δ i * partial1 i ff (boxMidR b) +
        (1 / 2 : ℝ) * (if box.getA i then (((root.getE i i).lo : ℝ) / (pS56 : ℝ) - offR i) * (δ i) ^
          2 else 0) := by
    intro i; unfold pQuadCostCoord56
    cases hi : box.getA i
    · simp [hδ0 i hi]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hwi_pos_I : 0 < box.getW i := hactW i hi
      set Gi := fIabs (root.getG i)
      set offI := (List.finRange 6).foldl (fun acc j =>
        if j == i || !box.getA j then acc else acc + fCeilDiv (fIabs (root.getE i j) * box.getW j)
          (box.getW i)) 0
      set diI := (root.getE i i).lo - offI
      have hoff_le : offR i ≤ (offI : ℝ) / (pS56 : ℝ) := by
        have hoff_eq : offI = ∑ j : Fin 6,
            if j = i then (0 : Int) else if box.getA j then fCeilDiv (fIabs (root.getE i j) *
              box.getW j) (box.getW i) else 0 := by
          rw [← f56_foldl_int_add_eq_sum]; dsimp only [offI]; congr 1; funext acc j
          by_cases hji : j = i
          · simp [hji]
          · cases hj : box.getA j <;> simp [hji]
        rw [hoff_eq, Int.cast_sum, Finset.sum_div]; unfold offR; simp only [hi, ↓reduceIte]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · simp [hji]
        · cases hj : box.getA j
          · simp [hji]
          · simp only [hji, ↓reduceIte, R]
            have hc := f56_div_le_fCeilDiv (fIabs (root.getE i j) * box.getW j) (box.getW i)
              hwi_pos_I
            push_cast at hc
            have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
            have hrw : ((fIabs (root.getE i j) : ℝ) * (box.getW j : ℝ) / (box.getW i : ℝ)) / (pS56 :
              ℝ) =
                ((fIabs (root.getE i j) : ℝ) / (pS56 : ℝ)) * ((box.getW j : ℝ) / (box.getW i : ℝ))
                  := by ring
            linarith
      have hdi_le : (diI : ℝ) / (pS56 : ℝ) ≤ ((root.getE i i).lo : ℝ) / (pS56 : ℝ) - offR i := by
        have : (diI : ℝ) / (pS56 : ℝ) = ((root.getE i i).lo : ℝ) / (pS56 : ℝ) - (offI : ℝ) / (pS56 :
          ℝ) := by
          simp only [diI, Int.cast_sub, sub_div]
        linarith
      have hg_bd : |partial1 i ff (boxMidR b)| ≤ (Gi : ℝ) / (pS56 : ℝ) := fqiMem_iabs (h.g_mem i hi)
      have hlin_i : -((Gi : ℝ) / (pS56 : ℝ)) * |δ i| ≤ δ i * partial1 i ff (boxMidR b) := by
        have habs : |δ i * partial1 i ff (boxMidR b)| ≤ |δ i| * ((Gi : ℝ) / (pS56 : ℝ)) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _)
        linarith [(abs_le.mp habs).1]
      set u : ℝ := |δ i|
      have hu_nn : 0 ≤ u := abs_nonneg _
      have hu_le : u ≤ (box.getW i : ℝ) / (pS56 : ℝ) := flatBox_delta_bound hv hx i
      have hu_sq : u ^ 2 = (δ i) ^ 2 := sq_abs _
      have hphi_le : -((Gi : ℝ) / (pS56 : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * u ^ 2 ≤
          δ i * partial1 i ff (boxMidR b) + (1 / 2 : ℝ) * (((root.getE i i).lo : ℝ) / (pS56 : ℝ) -
            offR i) * (δ i) ^ 2 := by
        rw [hu_sq]; nlinarith [sq_nonneg (δ i)]
      split
      · rename_i hbr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
        have hdi_pos : (0 : ℝ) < (diI : ℝ) := by exact_mod_cast hbr.1
        have h2di_pos : (0 : Int) < 2 * diI := by omega
        have hc := f56_div_le_fCeilDiv (Gi * Gi) (2 * diI) h2di_pos
        push_cast at hc
        have hsq : 0 ≤ (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * (u - (Gi : ℝ) / (diI : ℝ)) ^ 2 := by
          have : (0 : ℝ) < (diI : ℝ) / (pS56 : ℝ) := div_pos hdi_pos hpS; positivity
        have hcomp : -((Gi : ℝ) / (pS56 : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * u ^ 2 =
            (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * (u - (Gi : ℝ) / (diI : ℝ)) ^ 2 -
            ((Gi : ℝ) * (Gi : ℝ) / (2 * (diI : ℝ))) / (pS56 : ℝ) := by
          field_simp [ne_of_gt hdi_pos, ne_of_gt hpS]; ring
        have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        linarith
      · rename_i hbr
        have hc1 := f56_div_le_fCeilDiv (Gi * box.getW i) pS56 f56_pS_pos_I
        have hf1 := f56_ediv_le (diI * box.getW i * box.getW i) cholTwoPS2_56 f56_cholTwoPS2_pos_I
        push_cast at hc1 hf1; rw [f56_cholTwoPS2_R] at hf1
        set wR : ℝ := (box.getW i : ℝ) / (pS56 : ℝ)
        have hphi_w : -((Gi : ℝ) / (pS56 : ℝ)) * wR + (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * wR ^
          2 ≤
            -((Gi : ℝ) / (pS56 : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * u ^ 2 := by
          by_cases hdp : (0 : Int) < diI
          · have hnot : ¬ (Gi * pS56 ≤ diI * box.getW i) := fun hle => hbr (by simp [hdp, hle])
            have hgtR : (diI : ℝ) * (box.getW i : ℝ) < (Gi : ℝ) * (pS56 : ℝ) := by
              exact_mod_cast lt_of_not_ge hnot
            have hdw : ((diI : ℝ) / (pS56 : ℝ)) * wR < (Gi : ℝ) / (pS56 : ℝ) := by
              simp only [wR]; rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hpS hpS) hpS];
                nlinarith
            have hdiR : (0 : ℝ) < (diI : ℝ) / (pS56 : ℝ) := div_pos (by exact_mod_cast hdp) hpS
            have hfac : (-((Gi : ℝ) / (pS56 : ℝ)) * u + (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * u ^
              2) -
                (-((Gi : ℝ) / (pS56 : ℝ)) * wR + (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * wR ^ 2) =
                (wR - u) * ((Gi : ℝ) / (pS56 : ℝ) - (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * (wR +
                  u)) := by ring
            have := mul_nonneg (by linarith : 0 ≤ wR - u) (by nlinarith : 0 ≤ (Gi : ℝ) / (pS56 : ℝ)
              - (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * (wR + u))
            linarith
          · have hdi_np : (diI : ℝ) / (pS56 : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hdp) (le_of_lt hpS)
            have hGi_nn : (0 : ℝ) ≤ (Gi : ℝ) / (pS56 : ℝ) := le_trans (abs_nonneg _) hg_bd
            have hu2_le : u ^ 2 ≤ wR ^ 2 := by nlinarith
            nlinarith
        have hr1 : ((Gi : ℝ) / (pS56 : ℝ)) * wR = ((Gi : ℝ) * (box.getW i : ℝ) / (pS56 : ℝ)) / (pS56
          : ℝ) := by simp only [wR]; ring
        have hr2 : (1 / 2 : ℝ) * ((diI : ℝ) / (pS56 : ℝ)) * wR ^ 2 =
            ((diI : ℝ) * (box.getW i : ℝ) * (box.getW i : ℝ) / (2 * (pS56 : ℝ) * (pS56 : ℝ))) /
              (pS56 : ℝ) := by simp only [wR]; ring
        have hd1 := div_le_div_of_nonneg_right hc1 (le_of_lt hpS)
        have hd2 := div_le_div_of_nonneg_right hf1 (le_of_lt hpS)
        unfold pFloorDiv; rw [Int.cast_sub, sub_div]; linarith
  unfold pCheckQuadCert56 at hok
  simp only [decide_eq_true_eq] at hok
  rw [f56_foldl_int_add_eq_sum] at hok
  have hokR : (∑ i : Fin 6, (pQuadCostCoord56 box root i : ℝ) / (pS56 : ℝ)) < (root.v.lo : ℝ) /
    (pS56 : ℝ) := by
    rw [← Finset.sum_div, ← Int.cast_sum]
    exact div_lt_div_of_pos_right (by exact_mod_cast hok) hpS
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change ff x = ff (boxMidR b) + (∑ i, δ i * partial1 i ff (boxMidR b)) +
    (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i ff ξ at hTay
  linarith [h.v_mem.1]

/-! ### `2^56` Dual-Shifted Cholesky Soundness (`verifyDualCholWitness56_pos` &
`pCheckDualChol56_pos`) -/

private theorem f56_abs_mid_bound {lo hi m : Int} {v : ℝ}
    (hlo : (lo : ℝ) / (pS56 : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ) / (pS56 : ℝ)) :
    |v - (m : ℝ) / (pS56 : ℝ)| ≤ ((max (m - lo) (hi - m) : Int) : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  have h1 : ((m - lo : Int) : ℝ) ≤ ((max (m - lo) (hi - m) : Int) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have h2 : ((hi - m : Int) : ℝ) ≤ ((max (m - lo) (hi - m) : Int) : ℝ) := by
    exact_mod_cast le_max_right _ _
  rw [Int.cast_sub] at h1 h2
  have hd1 := div_le_div_of_nonneg_right h1 (le_of_lt hpS)
  have hd2 := div_le_div_of_nonneg_right h2 (le_of_lt hpS)
  rw [sub_div] at hd1 hd2; rw [abs_le]; exact ⟨by linarith, by linarith⟩

private theorem f56_abs_mid_bound0 {lo hi m : Int} {v : ℝ}
    (hlo : (lo : ℝ) / (pS56 : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ) / (pS56 : ℝ)) :
    |(m : ℝ) / (pS56 : ℝ) - v| ≤ ((max 0 (max (m - lo) (hi - m)) : Int) : ℝ) / (pS56 : ℝ) := by
  have h1 := f56_abs_mid_bound (lo := lo) (hi := hi) (m := m) hlo hhi
  rw [abs_sub_comm] at h1
  have hle : ((max (m - lo) (hi - m) : Int) : ℝ) ≤ ((max 0 (max (m - lo) (hi - m)) : Int) : ℝ) := by
    exact_mod_cast le_max_right 0 _
  exact le_trans h1 (div_le_div_of_nonneg_right hle (le_of_lt f56_pS_pos_R))

private noncomputable def cholLR56 (box : FlatBox56) (L : Fin 6 → Fin 6 → Int) (i k : Fin 6) : ℝ :=
  if (decide (k.val ≤ i.val) && box.getA k) = true then (L i k : ℝ) / (cholSL56 : ℝ) else 0

private noncomputable def cholDR56 (box : FlatBox56) (D : Fin 6 → Int) (k : Fin 6) : ℝ :=
  if box.getA k = true then (D k : ℝ) / (pS56 : ℝ) else 0

private noncomputable def cholYR56 (box : FlatBox56) (y : Fin 6 → Int) (k : Fin 6) : ℝ :=
  if box.getA k = true then (y k : ℝ) / (pS56 : ℝ) else 0

private noncomputable def cholMR56 (box : FlatBox56) (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i
  j : Fin 6) : ℝ :=
  ∑ k : Fin 6, cholLR56 box L i k * cholLR56 box L j k * cholDR56 box D k

private theorem f56_chol_stepA (box : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (y : Fin 6 → Int) (δ g : Fin 6 → ℝ)
    (hactW : ∀ i, box.getA i = true → 0 < box.getW i)
    (hδ_bd : ∀ i, |δ i| ≤ (box.getW i : ℝ) / (pS56 : ℝ))
    (hδ0 : ∀ i, box.getA i = false → δ i = 0)
    (hg_mem : ∀ i, box.getA i = true → fqiMem (root.getG i) (g i)) :
    -(∑ i : Fin 6, (cholCostLinCoord56 box root L y i : ℝ) / (pS56 : ℝ)) ≤
      (∑ i : Fin 6, δ i * g i) - ∑ i : Fin 6, δ i * (∑ k : Fin 6, cholLR56 box L i k * cholYR56 box
        y k) := by
  have hpS := f56_pS_pos_R
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold cholCostLinCoord56
  cases hi : box.getA i
  · simp [hδ0 i hi]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwi_pos_I := hactW i hi
    obtain ⟨hglo, hghi⟩ := hg_mem i hi
    have hrg_bd : |g i - (cholG0_56 root i : ℝ) / (pS56 : ℝ)| ≤ (cholRg_56 root i : ℝ) / (pS56 : ℝ)
      :=
      f56_abs_mid_bound hglo hghi
    set p : Fin 6 → Bool := fun k => decide (k.val ≤ i.val) && box.getA k
    set sumLo := (List.finRange 6).foldl (fun acc k => if p k then acc + pFloorDiv (L i k * y k)
      cholSL56 else acc) 0
    set sumHi := (List.finRange 6).foldl (fun acc k => if p k then acc + fCeilDiv (L i k * y k)
      cholSL56 else acc) 0
    have hLy_lo : (sumLo : ℝ) / (pS56 : ℝ) ≤ ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k :=
      by
      dsimp only [sumLo]; rw [f56_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · have hpk' : (decide (k.val ≤ i.val) && box.getA k) = false := hpk
        simp only [cholLR56, hpk', Bool.false_eq_true, ↓reduceIte, zero_mul, Int.cast_zero,
          zero_div, le_refl]
      · have hpk' : (decide (k.val ≤ i.val) && box.getA k) = true := hpk
        have hactk : box.getA k = true := by simp only [Bool.and_eq_true] at hpk'; exact hpk'.2
        unfold cholLR56 cholYR56
        rw [hpk', hactk]
        simp only [↓reduceIte]
        have hf := f56_ediv_le (L i k * y k) cholSL56 f56_cholSL_pos_I
        push_cast at hf
        have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (y k : ℝ) / (cholSL56 : ℝ)) / (pS56 : ℝ) =
            ((L i k : ℝ) / (cholSL56 : ℝ)) * ((y k : ℝ) / (pS56 : ℝ)) := by ring
        unfold pFloorDiv; linarith
    have hLy_hi : ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k ≤ (sumHi : ℝ) / (pS56 : ℝ) :=
      by
      dsimp only [sumHi]; rw [f56_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · have hpk' : (decide (k.val ≤ i.val) && box.getA k) = false := hpk
        simp only [cholLR56, hpk', Bool.false_eq_true, ↓reduceIte, zero_mul, Int.cast_zero,
          zero_div, le_refl]
      · have hpk' : (decide (k.val ≤ i.val) && box.getA k) = true := hpk
        have hactk : box.getA k = true := by simp only [Bool.and_eq_true] at hpk'; exact hpk'.2
        unfold cholLR56 cholYR56
        rw [hpk', hactk]
        simp only [↓reduceIte]
        have hc := f56_div_le_fCeilDiv (L i k * y k) cholSL56 f56_cholSL_pos_I
        push_cast at hc
        have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (y k : ℝ) / (cholSL56 : ℝ)) / (pS56 : ℝ) =
            ((L i k : ℝ) / (cholSL56 : ℝ)) * ((y k : ℝ) / (pS56 : ℝ)) := by ring
        linarith
    set gres := max 0 (max (cholG0_56 root i - sumLo) (sumHi - cholG0_56 root i))
    have hgres_bd := f56_abs_mid_bound0 (lo := sumLo) (hi := sumHi) (m := cholG0_56 root i) hLy_lo
      hLy_hi
    have htot_diff : |g i - ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k| ≤ ((gres + cholRg_56
      root i : Int) : ℝ) / (pS56 : ℝ) := by
      have htri := abs_add_le (g i - (cholG0_56 root i : ℝ) / (pS56 : ℝ))
        ((cholG0_56 root i : ℝ) / (pS56 : ℝ) - ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k)
      have heq : (g i - (cholG0_56 root i : ℝ) / (pS56 : ℝ)) +
          ((cholG0_56 root i : ℝ) / (pS56 : ℝ) - ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k)
            =
          g i - ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k := by ring
      rw [heq] at htri; rw [Int.cast_add, add_div]; linarith
    have hc := f56_div_le_fCeilDiv ((gres + cholRg_56 root i) * box.getW i) pS56 f56_pS_pos_I
    push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hprod : |δ i * (g i - ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k)| ≤
        ((fCeilDiv ((gres + cholRg_56 root i) * box.getW i) pS56 : Int) : ℝ) / (pS56 : ℝ) := by
      rw [abs_mul]
      have h1 := mul_le_mul (hδ_bd i) htot_diff (abs_nonneg _) (by positivity)
      have hrw : ((box.getW i : ℝ) / (pS56 : ℝ)) * (((gres + cholRg_56 root i : Int) : ℝ) / (pS56 :
        ℝ)) =
          (((gres : ℝ) + (cholRg_56 root i : ℝ)) * (box.getW i : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) := by
        rw [Int.cast_add]; ring
      linarith
    have hneg := (abs_le.mp hprod).1
    have hsub_eq : δ i * g i - δ i * ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k =
        δ i * (g i - ∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k) := by ring
    linarith

private def flatCholEntryResidual (box : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i j : Fin 6) : Int :=
  let kmax := min i.val j.val
  let sLo := (List.finRange 6).foldl (fun a k =>
    if k.val ≤ kmax && box.getA k then a + pFloorDiv (L i k * L j k * D k) pS56 else a) 0
  let sHi := (List.finRange 6).foldl (fun a k =>
    if k.val ≤ kmax && box.getA k then a + fCeilDiv (L i k * L j k * D k) pS56 else a) 0
  let aij := cholHMid_56 root i j
  max 0 (max (aij - sLo) (sHi - aij))

private noncomputable def flatCholEntryRadius (box : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i j : Fin 6) : ℝ :=
  (cholHRad_56 root i j : ℝ) / (pS56 : ℝ) +
    (flatCholEntryResidual box root L D i j : ℝ) / (pS56 : ℝ)

private theorem f56_chol_coordLower (box : FlatBox56) (root : FlatJet6)
    (lam1024 : Fin 6 → Nat) (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int)
    (δ : Fin 6 → ℝ) (H : Fin 6 → Fin 6 → ℝ)
    (hactW : ∀ i, box.getA i = true → 0 < box.getW i)
    (hδ_bd : ∀ i, |δ i| ≤ (box.getW i : ℝ) / (pS56 : ℝ))
    (hδ0 : ∀ i, box.getA i = false → δ i = 0)
    (hH_mem : ∀ i j, box.getA i = true → box.getA j = true →
      fqiMem (root.getE i j) (H i j)) :
    let R_tot := flatCholEntryRadius box root L D
    ∀ i : Fin 6,
      -((cholCostShCoord56 box root lam1024 L D i : ℝ) / (pS56 : ℝ)) ≤
        (1 / 2 : ℝ) * ((H i i - cholMR56 box L D i i) * (δ i) ^ 2 -
          (if box.getA i then
            (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R_tot i j * ((box.getW j :
              ℝ) / (box.getW i : ℝ)) else 0)
            * (δ i) ^ 2 else 0)) := by
  intro R_tot
  let rM := flatCholEntryResidual box root L D
  have hpS := f56_pS_pos_R
  intro i; unfold cholCostShCoord56
  cases hi : box.getA i
  · simp [hδ0 i hi]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwi_pos_I := hactW i hi
    have heii_lo : ((root.getE i i).lo : ℝ) / (pS56 : ℝ) ≤ H i i := (hH_mem i i hi hi).1
    set pi : Fin 6 → Bool := fun k => decide (k.val ≤ i.val) && box.getA k
    set mHiDiag := (List.finRange 6).foldl (fun acc k => if pi k then acc + fCeilDiv (L i k * L i
      k * D k) pS56 else acc) 0
    have hMii_hi : cholMR56 box L D i i ≤ (mHiDiag : ℝ) / (pS56 : ℝ) := by
      dsimp only [mHiDiag, cholMR56]; rw [f56_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : pi k
      · have hpk' : (decide (k.val ≤ i.val) && box.getA k) = false := hpk
        simp only [cholLR56, hpk', Bool.false_eq_true, ↓reduceIte, zero_mul, Int.cast_zero,
          zero_div, le_refl]
      · have hpk' : (decide (k.val ≤ i.val) && box.getA k) = true := hpk
        have hactk : box.getA k = true := by simp only [Bool.and_eq_true] at hpk'; exact hpk'.2
        unfold cholLR56 cholDR56
        rw [hpk', hactk]
        simp only [↓reduceIte]
        have hc := f56_div_le_fCeilDiv (L i k * L i k * D k) pS56 f56_pS_pos_I; push_cast at hc
        have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (L i k : ℝ) * (D k : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) =
            ((L i k : ℝ) / (cholSL56 : ℝ)) * ((L i k : ℝ) / (cholSL56 : ℝ)) * ((D k : ℝ) / (pS56 :
              ℝ)) := by
          rw [← f56_cholSL_sq]; ring
        linarith
    set mOff := (List.finRange 6).foldl (fun acc j =>
      if j == i || !box.getA j then acc else acc + fCeilDiv (rM i j * box.getW j) (box.getW i)) 0
    have hoff_rad_eq : cholOffRad_56 box root i = ∑ j : Fin 6,
        if j = i then (0 : Int) else if box.getA j then fCeilDiv (cholHRad_56 root i j * box.getW
          j) (box.getW i) else 0 := by
      rw [← f56_foldl_int_add_eq_sum]; unfold cholOffRad_56; congr 1; funext a j
      by_cases hji : j = i
      · simp [hji]
      · cases hj : box.getA j <;> simp [hji]
    have hmOff_eq : mOff = ∑ j : Fin 6,
        if j = i then (0 : Int) else if box.getA j then fCeilDiv (rM i j * box.getW j) (box.getW
          i) else 0 := by
      rw [← f56_foldl_int_add_eq_sum]; dsimp only [mOff]; congr 1; funext a j
      by_cases hji : j = i
      · simp [hji]
      · cases hj : box.getA j <;> simp [hji]
    have hR_sum_le : (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R_tot i j *
      ((box.getW j : ℝ) / (box.getW i : ℝ)) else 0) ≤
        ((cholOffRad_56 box root i : ℝ) + (mOff : ℝ)) / (pS56 : ℝ) := by
      rw [add_div, hoff_rad_eq, hmOff_eq, Int.cast_sum, Int.cast_sum, Finset.sum_div,
        Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · cases hj : box.getA j
        · simp [hji]
        · simp only [hji, ↓reduceIte, R_tot, flatCholEntryRadius]
          have hc1 := f56_div_le_fCeilDiv (cholHRad_56 root i j * box.getW j) (box.getW i)
            hwi_pos_I
          have hc2 := f56_div_le_fCeilDiv (rM i j * box.getW j) (box.getW i) hwi_pos_I
          push_cast at hc1 hc2
          have hd1 := div_le_div_of_nonneg_right hc1 (le_of_lt hpS)
          have hd2 := div_le_div_of_nonneg_right hc2 (le_of_lt hpS)
          have hrw1 : ((cholHRad_56 root i j : ℝ) * (box.getW j : ℝ) / (box.getW i : ℝ)) / (pS56 :
            ℝ) =
              ((cholHRad_56 root i j : ℝ) / (pS56 : ℝ)) * ((box.getW j : ℝ) / (box.getW i : ℝ)) :=
                by ring
          have hrw2 : ((rM i j : ℝ) * (box.getW j : ℝ) / (box.getW i : ℝ)) / (pS56 : ℝ) =
              ((rM i j : ℝ) / (pS56 : ℝ)) * ((box.getW j : ℝ) / (box.getW i : ℝ)) := by ring
          linarith
    set defI := cholDeficitCoord56 box root lam1024 L D i
    have hdeq : defI = max 0 (mHiDiag + mOff - cholA_56 box root lam1024 i i) := by
      dsimp only [defI, cholDeficitCoord56]; simp only [hi, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]; rfl
    have hdef_ge : (mHiDiag : ℝ) + (mOff : ℝ) - (cholA_56 box root lam1024 i i : ℝ) ≤ (defI : ℝ)
      := by
      rw [hdeq]; exact_mod_cast le_max_right (0 : Int) _
    have hdef_nn : (0 : ℝ) ≤ (defI : ℝ) := by rw [hdeq]; exact_mod_cast le_max_left (0 : Int) _
    have hAii : cholA_56 box root lam1024 i i = (root.getE i i).lo - cholOffRad_56 box root i +
      (lam1024 i : Int) * cholLamScale56 := by
      unfold cholA_56; simp [hi]
    have hAiiR : (cholA_56 box root lam1024 i i : ℝ) =
        ((root.getE i i).lo : ℝ) - (cholOffRad_56 box root i : ℝ) + (lam1024 i : ℝ) *
          (cholLamScale56 : ℝ) := by
      rw [hAii]; push_cast; ring
    have hcoeff_ge : -((((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) / (pS56 : ℝ)) ≤
        (H i i - cholMR56 box L D i i) -
        (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R_tot i j * ((box.getW j : ℝ)
          / (box.getW i : ℝ)) else 0) := by
      have hlin_num : ((mHiDiag : ℝ) + (mOff : ℝ) + (cholOffRad_56 box root i : ℝ) - ((root.getE i
        i).lo : ℝ)) ≤
          (((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) := by push_cast; linarith
      have hd := div_le_div_of_nonneg_right hlin_num (le_of_lt hpS)
      have hsp : ((mHiDiag : ℝ) + (mOff : ℝ) + (cholOffRad_56 box root i : ℝ) - ((root.getE i
        i).lo : ℝ)) / (pS56 : ℝ) =
          (mHiDiag : ℝ) / (pS56 : ℝ) + ((cholOffRad_56 box root i : ℝ) + (mOff : ℝ)) / (pS56 : ℝ)
            - ((root.getE i i).lo : ℝ) / (pS56 : ℝ) := by ring
      linarith
    have hlam_nn : (0 : ℝ) ≤ (((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) := by
      push_cast
      have h1 : (0 : ℝ) ≤ (lam1024 i : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (cholLamScale56 : ℝ) := by norm_num [cholLamScale56]
      nlinarith
    have hδ2_le : (δ i) ^ 2 ≤ ((box.getW i : ℝ) / (pS56 : ℝ)) ^ 2 := by
      have hb := hδ_bd i
      have h1 : |δ i| ^ 2 ≤ ((box.getW i : ℝ) / (pS56 : ℝ)) ^ 2 := by nlinarith [abs_nonneg (δ i)]
      rwa [sq_abs] at h1
    have hc := f56_div_le_fCeilDiv (((lam1024 i : Int) * cholLamScale56 + defI) * box.getW i *
      box.getW i) cholTwoPS2_56 f56_cholTwoPS2_pos_I
    push_cast at hc; rw [f56_cholTwoPS2_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) / (pS56 :
      ℝ)) * ((box.getW i : ℝ) / (pS56 : ℝ)) ^ 2 =
        ((((lam1024 i : ℝ) * (cholLamScale56 : ℝ) + (defI : ℝ)) * (box.getW i : ℝ) * (box.getW i :
          ℝ)) / (2 * (pS56 : ℝ) * (pS56 : ℝ))) / (pS56 : ℝ) := by
      push_cast; ring
    have hmul1 : -((1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) / (pS56
      : ℝ)) * (δ i) ^ 2) ≤
        (1 / 2 : ℝ) * ((H i i - cholMR56 box L D i i) * (δ i) ^ 2 -
          (∑ j : Fin 6, if j = i then (0 : ℝ) else if box.getA j then R_tot i j * ((box.getW j :
            ℝ) / (box.getW i : ℝ)) else 0) * (δ i) ^ 2) := by
      nlinarith [sq_nonneg (δ i)]
    have hmul2 : (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) / (pS56 :
      ℝ)) * (δ i) ^ 2 ≤
        (1 / 2 : ℝ) * ((((lam1024 i : Int) * cholLamScale56 + defI : Int) : ℝ) / (pS56 : ℝ)) *
          ((box.getW i : ℝ) / (pS56 : ℝ)) ^ 2 := by
      have := div_nonneg hlam_nn (le_of_lt hpS); nlinarith
    linarith

private theorem f56_chol_stepB (box : FlatBox56) (root : FlatJet6)
    (lam1024 : Fin 6 → Nat) (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int)
    (δ : Fin 6 → ℝ) (H : Fin 6 → Fin 6 → ℝ)
    (hactW : ∀ i, box.getA i = true → 0 < box.getW i)
    (hδ_bd : ∀ i, |δ i| ≤ (box.getW i : ℝ) / (pS56 : ℝ))
    (hδ0 : ∀ i, box.getA i = false → δ i = 0)
    (hH_mem : ∀ i j, box.getA i = true → box.getA j = true → fqiMem (root.getE i j) (H i j)) :
    -(∑ i : Fin 6, (cholCostShCoord56 box root lam1024 L D i : ℝ) / (pS56 : ℝ)) ≤
      (1 / 2 : ℝ) * ((∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * H i j) -
        ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR56 box L D i j) := by
  have hpS := f56_pS_pos_R
  have hsplit : ∀ (F : Fin 6 → Fin 6 → ℝ),
      ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * F i j =
        (∑ i : Fin 6, F i i * (δ i) ^ 2) +
        ∑ i : Fin 6, ∑ j : Fin 6, if j = i then (0 : ℝ) else δ i * δ j * F i j := by
    intro F; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1; · ring
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp [Finset.mem_erase, Finset.mem_filter]
  have hdiff_dbl : (∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * H i j) -
      (∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR56 box L D i j) =
      ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * (H i j - cholMR56 box L D i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff_dbl, hsplit]
  set rM := flatCholEntryResidual box root L D
  have hrM_sym : ∀ i j : Fin 6, rM j i = rM i j := by
    intro i j; dsimp only [rM, flatCholEntryResidual]
    have hmin : min j.val i.val = min i.val j.val := Nat.min_comm _ _
    have hm1 : (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min j.val i.val && box.getA k then a + pFloorDiv (L j k * L i k * D k) pS56 else
          a) 0 =
        (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min i.val j.val && box.getA k then a + pFloorDiv (L i k * L j k * D k) pS56 else
          a) 0 := by
      congr 1; funext a k; rw [hmin, Int.mul_comm (L j k) (L i k)]
    have hm2 : (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min j.val i.val && box.getA k then a + fCeilDiv (L j k * L i k * D k) pS56 else
          a) 0 =
        (List.finRange 6).foldl (fun a k =>
        if k.val ≤ min i.val j.val && box.getA k then a + fCeilDiv (L i k * L j k * D k) pS56 else
          a) 0 := by
      congr 1; funext a k; rw [hmin, Int.mul_comm (L j k) (L i k)]
    have hmid : cholHMid_56 root j i = cholHMid_56 root i j := by unfold cholHMid_56; rw
      [flatJet_getE_comm]
    rw [hm1, hm2, hmid]
  set R_tot := flatCholEntryRadius box root L D
  have hR_sym : ∀ i j, R_tot j i = R_tot i j := fun i j => by
    have hrad : cholHRad_56 root j i = cholHRad_56 root i j := by unfold cholHRad_56; rw
      [flatJet_getE_comm]
    change (cholHRad_56 root j i : ℝ) / (pS56 : ℝ) + (rM j i : ℝ) / (pS56 : ℝ) =
      (cholHRad_56 root i j : ℝ) / (pS56 : ℝ) + (rM i j : ℝ) / (pS56 : ℝ)
    rw [hrad, hrM_sym]
  have hE_bd : ∀ i j, i ≠ j → box.getA i = true → box.getA j = true → |H i j - cholMR56 box L D i j|
    ≤ R_tot i j := by
    intro i j _ hi hj
    obtain ⟨helo, hehi⟩ := hH_mem i j hi hj
    have hrad : |H i j - (cholHMid_56 root i j : ℝ) / (pS56 : ℝ)| ≤ (cholHRad_56 root i j : ℝ) /
      (pS56 : ℝ) :=
      f56_abs_mid_bound helo hehi
    set p : Fin 6 → Bool := fun k => decide (k.val ≤ min i.val j.val) && box.getA k
    set sLo := (List.finRange 6).foldl (fun a k => if p k then a + pFloorDiv (L i k * L j k * D k)
      pS56 else a) 0
    set sHi := (List.finRange 6).foldl (fun a k => if p k then a + fCeilDiv (L i k * L j k * D k)
      pS56 else a) 0
    have hM_lo : (sLo : ℝ) / (pS56 : ℝ) ≤ cholMR56 box L D i j := by
      dsimp only [sLo, cholMR56]; rw [f56_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · have hz : cholLR56 box L i k * cholLR56 box L j k * cholDR56 box D k = 0 := by
          cases hact : box.getA k
          · simp [cholDR56, hact]
          · have hnot : ¬ k.val ≤ min i.val j.val := by
              simp only [p, hact, Bool.and_true, decide_eq_false_iff_not] at hpk; exact hpk
            by_cases hki : k.val ≤ i.val
            · have hkj : ¬ k.val ≤ j.val := fun h => hnot (Nat.le_min.mpr ⟨hki, h⟩)
              simp [cholLR56, hkj]
            · simp [cholLR56, hki]
        simp [hz]
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hpk
        have hki : (decide (k.val ≤ i.val) && box.getA k) = true := by simp [le_trans hpk.1
          (Nat.min_le_left _ _), hpk.2]
        have hkj : (decide (k.val ≤ j.val) && box.getA k) = true := by simp [le_trans hpk.1
          (Nat.min_le_right _ _), hpk.2]
        unfold cholLR56 cholDR56
        rw [hki, hkj, hpk.2]
        simp only [↓reduceIte]
        have hf := f56_ediv_le (L i k * L j k * D k) pS56 f56_pS_pos_I; push_cast at hf
        have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (L j k : ℝ) * (D k : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) =
            ((L i k : ℝ) / (cholSL56 : ℝ)) * ((L j k : ℝ) / (cholSL56 : ℝ)) * ((D k : ℝ) / (pS56 :
              ℝ)) := by
          rw [← f56_cholSL_sq]; ring
        unfold pFloorDiv; linarith
    have hM_hi : cholMR56 box L D i j ≤ (sHi : ℝ) / (pS56 : ℝ) := by
      dsimp only [sHi, cholMR56]; rw [f56_foldl_int_ite, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      cases hpk : p k
      · have hz : cholLR56 box L i k * cholLR56 box L j k * cholDR56 box D k = 0 := by
          cases hact : box.getA k
          · simp [cholDR56, hact]
          · have hnot : ¬ k.val ≤ min i.val j.val := by
              simp only [p, hact, Bool.and_true, decide_eq_false_iff_not] at hpk; exact hpk
            by_cases hki : k.val ≤ i.val
            · have hkj : ¬ k.val ≤ j.val := fun h => hnot (Nat.le_min.mpr ⟨hki, h⟩)
              simp [cholLR56, hkj]
            · simp [cholLR56, hki]
        simp [hz]
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hpk
        have hki : (decide (k.val ≤ i.val) && box.getA k) = true := by simp [le_trans hpk.1
          (Nat.min_le_left _ _), hpk.2]
        have hkj : (decide (k.val ≤ j.val) && box.getA k) = true := by simp [le_trans hpk.1
          (Nat.min_le_right _ _), hpk.2]
        unfold cholLR56 cholDR56
        rw [hki, hkj, hpk.2]
        simp only [↓reduceIte]
        have hc := f56_div_le_fCeilDiv (L i k * L j k * D k) pS56 f56_pS_pos_I; push_cast at hc
        have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
        have hrw : ((L i k : ℝ) * (L j k : ℝ) * (D k : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) =
            ((L i k : ℝ) / (cholSL56 : ℝ)) * ((L j k : ℝ) / (cholSL56 : ℝ)) * ((D k : ℝ) / (pS56 :
              ℝ)) := by
          rw [← f56_cholSL_sq]; ring
        linarith
    have hrM_bd :
        |(cholHMid_56 root i j : ℝ) / (pS56 : ℝ) - cholMR56 box L D i j| ≤
          (flatCholEntryResidual box root L D i j : ℝ) / (pS56 : ℝ) :=
      f56_abs_mid_bound0 hM_lo hM_hi
    have htri := abs_add_le (H i j - (cholHMid_56 root i j : ℝ) / (pS56 : ℝ))
      ((cholHMid_56 root i j : ℝ) / (pS56 : ℝ) - cholMR56 box L D i j)
    have heq : (H i j - (cholHMid_56 root i j : ℝ) / (pS56 : ℝ)) +
        ((cholHMid_56 root i j : ℝ) / (pS56 : ℝ) - cholMR56 box L D i j) = H i j - cholMR56 box L D
          i j := by ring
    rw [heq] at htri; dsimp only [R_tot, flatCholEntryRadius]; linarith
  have hoff := f56_offdiag_sym_lb box δ (fun i j => H i j - cholMR56 box L D i j) R_tot hactW hδ0
    hR_sym hE_bd
  have hcoordSh := f56_chol_coordLower box root lam1024 L D δ H hactW hδ_bd hδ0 hH_mem
  have hsumSh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoordSh i)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsumSh
  linarith

private theorem f56_chol_stepC (box : FlatBox56) (D y : Fin 6 → Int) (z : Fin 6 → ℝ)
    (hdPos : ∀ k, box.getA k = true → (0 : Int) < D k) :
    -(∑ k : Fin 6, (cholCostQCoord56 box D y k : ℝ) / (pS56 : ℝ)) ≤
      (∑ k : Fin 6, z k * cholYR56 box y k) + (1 / 2 : ℝ) * ∑ k : Fin 6, cholDR56 box D k * (z k) ^
        2 := by
  have hpS := f56_pS_pos_R
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold cholCostQCoord56
  cases hk : box.getA k
  · simp [cholDR56, cholYR56, hk]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, cholDR56, cholYR56, hk]
    have hDk_I := hdPos k hk
    have hDk : (0 : ℝ) < (D k : ℝ) := by exact_mod_cast hDk_I
    have h2Dk_I : (0 : Int) < 2 * D k := by omega
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((D k : ℝ) / (pS56 : ℝ)) * (z k + ((y k : ℝ) / (D k : ℝ))) ^ 2 :=
      by positivity
    have hcomp : z k * ((y k : ℝ) / (pS56 : ℝ)) + (1 / 2 : ℝ) * (((D k : ℝ) / (pS56 : ℝ)) * (z k) ^
      2) =
        (1 / 2 : ℝ) * ((D k : ℝ) / (pS56 : ℝ)) * (z k + ((y k : ℝ) / (D k : ℝ))) ^ 2 -
        ((y k : ℝ) * (y k : ℝ) / (2 * (D k : ℝ))) / (pS56 : ℝ) := by
      field_simp [ne_of_gt hDk, ne_of_gt hpS]; ring
    have hc := f56_div_le_fCeilDiv (y k * y k) (2 * D k) h2Dk_I; push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    linarith

theorem verifyDualCholWitness56_pos {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (lam1024 : Fin 6 → Nat) (L : Fin 6 → Fin 6 → Int) (D y : Fin 6 → Int)
    (hok : verifyDualCholWitness56 (mkFlatBox56 b) root lam1024 L D y = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  set box := mkFlatBox56 b
  have hpS := f56_pS_pos_R
  have hactW : ∀ i, box.getA i = true → 0 < box.getW i := fun i hi => by
    rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
  unfold verifyDualCholWitness56 at hok; dsimp only at hok
  split at hok
  · cases hok
  · rename_i hdPos_not
    have hdPos : ∀ k : Fin 6, box.getA k = true → (0 : Int) < D k := by
      intro k hk
      have hall : (List.finRange 6).all (fun k => !box.getA k || decide (0 < D k)) = true := by
        cases h' : (List.finRange 6).all (fun k => !box.getA k || decide (0 < D k))
        · simp [h'] at hdPos_not
        · rfl
      have h1 := List.all_eq_true.mp hall k (List.mem_finRange k)
      simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1; exact h1
    simp only [decide_eq_true_eq] at hok
    rw [f56_foldl_int_add_eq_sum, f56_foldl_int_add_eq_sum, f56_foldl_int_add_eq_sum] at hok
    intro x hx
    obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point (D := {y | (tBox b).mem y}) (boxMidR_mem hv)
      (fun y hy t ht => tBox_convex b y hy hv t ht) h.diff2 hx
    set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
    have hδ0 : ∀ i, box.getA i = false → δ i = 0 := fun i hi => flatBox_inactive_delta_zero hv hx hi
    set z : Fin 6 → ℝ := fun k => ∑ i : Fin 6, δ i * cholLR56 box L i k
    have hlin_id : ∑ i : Fin 6, δ i * (∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k) =
        ∑ k : Fin 6, z k * cholYR56 box y k := by
      calc ∑ i : Fin 6, δ i * (∑ k : Fin 6, cholLR56 box L i k * cholYR56 box y k)
          = ∑ i : Fin 6, ∑ k : Fin 6, (δ i * cholLR56 box L i k) * cholYR56 box y k := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr
              rfl fun k _ => by ring
        _ = ∑ k : Fin 6, ∑ i : Fin 6, (δ i * cholLR56 box L i k) * cholYR56 box y k :=
          Finset.sum_comm
        _ = ∑ k : Fin 6, z k * cholYR56 box y k := by refine Finset.sum_congr rfl fun k _ => by rw
          [← Finset.sum_mul]
    have hquad_id : ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR56 box L D i j =
        ∑ k : Fin 6, cholDR56 box D k * (z k) ^ 2 := by
      calc ∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * cholMR56 box L D i j
          = ∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, cholDR56 box D k * ((δ i * cholLR56 box L i k) *
            (δ j * cholLR56 box L j k)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [cholMR56, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin 6, ∑ k : Fin 6, ∑ j : Fin 6, cholDR56 box D k * ((δ i * cholLR56 box L i k) *
          (δ j * cholLR56 box L j k)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, cholDR56 box D k * ((δ i * cholLR56 box L i k) *
          (δ j * cholLR56 box L j k)) :=
            Finset.sum_comm
        _ = ∑ k : Fin 6, cholDR56 box D k * (z k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [z, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hA := f56_chol_stepA box root L y δ (fun i => partial1 i ff (boxMidR b))
      hactW (flatBox_delta_bound hv hx) hδ0 h.g_mem
    have hB := f56_chol_stepB box root lam1024 L D δ (fun i j => partial2 j i ff ξ)
      hactW (flatBox_delta_bound hv hx) hδ0 (fun i j hi hj => h.e_mem i j hi hj ξ hξ)
    have hC := f56_chol_stepC box D y z hdPos
    have hokR : (∑ i : Fin 6, (cholCostLinCoord56 box root L y i : ℝ) / (pS56 : ℝ)) +
        (∑ i : Fin 6, (cholCostShCoord56 box root lam1024 L D i : ℝ) / (pS56 : ℝ)) +
        (∑ i : Fin 6, (cholCostQCoord56 box D y i : ℝ) / (pS56 : ℝ)) < (root.v.lo : ℝ) / (pS56 : ℝ)
          := by
      rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div,
          ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_sum, ← Int.cast_add, ← Int.cast_add]
      exact div_lt_div_of_pos_right (by exact_mod_cast hok) hpS
    rw [hlin_id] at hA; rw [hquad_id] at hB
    change ff x = ff (boxMidR b) + (∑ i, δ i * partial1 i ff (boxMidR b)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i ff ξ at hTay
    linarith [h.v_mem.1]

theorem pCheckDualChol56_pos {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (lam1024 : Fin 6 → Nat)
    (hok : pCheckDualChol56 (mkFlatBox56 b) root lam1024 = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  unfold pCheckDualChol56 at hok
  cases hw : computeDualCholWitness56 (mkFlatBox56 b) root lam1024 with
  | none => rw [hw] at hok; cases hok
  | some w =>
    rw [hw] at hok
    exact verifyDualCholWitness56_pos hv h lam1024 w.getL56 w.getD w.getY hok

/-! ## 6. Soundness of `MonoPin` & `ConcaveSplit` Evaluators at `2^56` -/

private theorem f56_hasDerivAt_update {f : (Fin 6 → ℝ) → ℝ} {b : CBox6}
    (hC2 : ∀ y, (tBox b).mem y → ContDiffAt ℝ 2 f y) (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ)
    (ht : (tBox b).mem (Function.update x k t)) :
    HasDerivAt (fun s => f (Function.update x k s)) (partial1 k f (Function.update x k t)) t := by
  have hupd : (fun s => Function.update x k s) =
      (fun s => Function.update x k t + (s - t) • coord k) := by
    funext s i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
    by_cases h : i = k
    · subst h; simp [Function.update, Pi.single]
    · simp [Function.update, Pi.single, h]
  have hγ : HasDerivAt (fun s => Function.update x k s) (coord k) t := by
    rw [hupd]
    exact (((hasDerivAt_id t).sub_const t).smul_const (coord k) |>.const_add (Function.update x k
      t)).congr_deriv (by simp)
  exact ((hC2 _ ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ

private theorem f56_hasDerivAt_partial1_update {f : (Fin 6 → ℝ) → ℝ} {b : CBox6}
    (hC2 : ∀ y, (tBox b).mem y → ContDiffAt ℝ 2 f y) (x : Fin 6 → ℝ) (k : Fin 6) (t : ℝ)
    (ht : (tBox b).mem (Function.update x k t)) :
    HasDerivAt (fun s => partial1 k f (Function.update x k s))
      (partial2 k k f (Function.update x k t)) t := by
  have hupd : (fun s => Function.update x k s) =
      (fun s => Function.update x k t + (s - t) • coord k) := by
    funext s i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
    by_cases h : i = k
    · subst h; simp [Function.update, Pi.single]
    · simp [Function.update, Pi.single, h]
  have hγ : HasDerivAt (fun s => Function.update x k s) (coord k) t := by
    rw [hupd]
    exact (((hasDerivAt_id t).sub_const t).smul_const (coord k) |>.const_add (Function.update x k
      t)).congr_deriv (by simp)
  exact (differentiableAt_partial1 (hC2 _ ht) k).hasFDerivAt.comp_hasDerivAt t hγ

private theorem f56_update_mem_tBox {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (k : Fin 6) {t : ℝ} (ht : t ∈ Set.Icc (qrToQ (b.lo k) : ℝ) (qrToQ (b.hi k) : ℝ)) :
    (tBox b).mem (Function.update x k t) := by
  intro i
  by_cases h : i = k
  · subst h; simp only [Function.update_self]; exact ht
  · simp only [Function.update_of_ne h]; exact hx i

theorem pCheckMonoDir56_sound {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (dim : Fin 6) (toHi : Bool)
    (hok : pCheckMonoDir56 (mkFlatBox56 b) root dim toHi = true) :
    ∀ x, (tBox b).mem x →
      ff (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) ≤
        ff x := by
  unfold pCheckMonoDir56 at hok
  cases hact : (mkFlatBox56 b).getA dim
  · simp [hact] at hok
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    intro x hx
    set a : ℝ := (qrToQ (b.lo dim) : ℝ)
    set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
    set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
    have hg_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g (partial1 dim ff (Function.update x dim t)) t
      :=
      fun t ht => f56_hasDerivAt_update h.diff2 x dim t (f56_update_mem_tBox hx dim ht)
    have hg_cont : ContinuousOn g (Set.Icc a c_hi) :=
      fun t ht => (hg_diff t ht).continuousAt.continuousWithinAt
    have hg_diffIoo : DifferentiableOn ℝ g (Set.Ioo a c_hi) :=
      fun t ht => (hg_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hx_mem : x dim ∈ Set.Icc a c_hi := hx dim
    have hx_upd : Function.update x dim (x dim) = x := Function.update_eq_self dim x
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hderiv_nn : ∀ t ∈ Set.Ioo a c_hi, 0 ≤ deriv g t := by
        intro t ht
        rw [(hg_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
        have hm := (fPBCoord56_mem hv h hact (f56_update_mem_tBox hx dim (Set.Ioo_subset_Icc_self
          ht))).1
        have h0 : (0 : ℝ) ≤ ((fPBCoord56 (mkFlatBox56 b) root dim).lo : ℝ) / (pS56 : ℝ) :=
          div_nonneg (by exact_mod_cast hok) (le_of_lt f56_pS_pos_R)
        exact le_trans h0 hm
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a c_hi) hg_cont
        (by simpa only [interior_Icc] using hg_diffIoo)
        (by simpa only [interior_Icc] using hderiv_nn)
      have ha_mem : a ∈ Set.Icc a c_hi := ⟨le_rfl, le_trans hx_mem.1 hx_mem.2⟩
      simpa only [g, hx_upd] using hmono ha_mem hx_mem hx_mem.1
    · simp only [↓reduceIte, decide_eq_true_eq] at hok ⊢
      have hderiv_np : ∀ t ∈ Set.Ioo a c_hi, deriv g t ≤ 0 := by
        intro t ht
        rw [(hg_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
        have hm := (fPBCoord56_mem hv h hact (f56_update_mem_tBox hx dim (Set.Ioo_subset_Icc_self
          ht))).2
        have h0 : ((fPBCoord56 (mkFlatBox56 b) root dim).hi : ℝ) / (pS56 : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) (le_of_lt f56_pS_pos_R)
        exact le_trans hm h0
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a c_hi) hg_cont
        (by simpa only [interior_Icc] using hg_diffIoo)
        (by simpa only [interior_Icc] using hderiv_np)
      have hb_mem : c_hi ∈ Set.Icc a c_hi := ⟨le_trans hx_mem.1 hx_mem.2, le_rfl⟩
      simpa only [g, hx_upd] using hanti hx_mem hb_mem hx_mem.2

private theorem f56_min_endpoints_of_antitone_deriv {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hanti : AntitoneOn g' (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    min (g a) (g b) ≤ g t := by
  by_contra hlt
  have hlt' : g t < min (g a) (g b) := not_le.mp hlt
  have hlt_a : g t < g a := lt_of_lt_of_le hlt' (min_le_left _ _)
  have hlt_b : g t < g b := lt_of_lt_of_le hlt' (min_le_right _ _)
  have hne_a : a < t := lt_of_le_of_ne ht.1 (fun heq => by subst heq; linarith)
  have hne_b : t < b := lt_of_le_of_ne ht.2 (fun heq => by subst heq; linarith)
  have hcont : ContinuousOn g (Set.Icc a b) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) :=
    fun s hs => (hg s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hslope1⟩ := exists_deriv_eq_slope g hne_a
    (hcont.mono (Set.Icc_subset_Icc le_rfl ht.2))
    (hdiff.mono (Set.Ioo_subset_Ioo le_rfl ht.2))
  obtain ⟨c2, hc2, hslope2⟩ := exists_deriv_eq_slope g hne_b
    (hcont.mono (Set.Icc_subset_Icc ht.1 le_rfl))
    (hdiff.mono (Set.Ioo_subset_Ioo ht.1 le_rfl))
  have hc1_mem : c1 ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) ht.2⟩
  have hc2_mem : c2 ∈ Set.Icc a b := ⟨le_trans ht.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  have hg'1 : g' c1 < 0 := by
    rw [← (hg c1 hc1_mem).deriv, hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg'2 : 0 < g' c2 := by
    rw [← (hg c2 hc2_mem).deriv, hslope2]; exact div_pos (by linarith) (by linarith)
  have hle := hanti hc1_mem hc2_mem (le_trans (le_of_lt hc1.2) (le_of_lt hc2.1))
  linarith

theorem pCheckConcave56_sound {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (_hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (dim : Fin 6)
    (hok : pCheckConcave56 (mkFlatBox56 b) root dim = true) :
    ∀ x, (tBox b).mem x →
      min (ff (Function.update x dim (qrToQ (b.lo dim) : ℝ)))
          (ff (Function.update x dim (qrToQ (b.hi dim) : ℝ))) ≤ ff x := by
  unfold pCheckConcave56 at hok
  cases hact : (mkFlatBox56 b).getA dim
  · simp [hact] at hok
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    intro x hx
    set a : ℝ := (qrToQ (b.lo dim) : ℝ)
    set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
    set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
    set g' : ℝ → ℝ := fun t => partial1 dim ff (Function.update x dim t)
    have hg_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g (g' t) t :=
      fun t ht => f56_hasDerivAt_update h.diff2 x dim t (f56_update_mem_tBox hx dim ht)
    have hg'_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g' (partial2 dim dim ff (Function.update x dim
      t)) t :=
      fun t ht => f56_hasDerivAt_partial1_update h.diff2 x dim t (f56_update_mem_tBox hx dim ht)
    have hg'_cont : ContinuousOn g' (Set.Icc a c_hi) :=
      fun t ht => (hg'_diff t ht).continuousAt.continuousWithinAt
    have hg'_diffIoo : DifferentiableOn ℝ g' (Set.Ioo a c_hi) :=
      fun t ht => (hg'_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hderiv2_np : ∀ t ∈ Set.Ioo a c_hi, deriv g' t ≤ 0 := by
      intro t ht
      rw [(hg'_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hm := (h.e_mem dim dim hact hact (Function.update x dim t)
        (f56_update_mem_tBox hx dim (Set.Ioo_subset_Icc_self ht))).2
      have h0 : ((root.getE dim dim).hi : ℝ) / (pS56 : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hok) (le_of_lt f56_pS_pos_R)
      exact le_trans hm h0
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a c_hi) hg'_cont
      (by simpa only [interior_Icc] using hg'_diffIoo)
      (by simpa only [interior_Icc] using hderiv2_np)
    have hx_upd : Function.update x dim (x dim) = x := Function.update_eq_self dim x
    simpa only [g, hx_upd] using f56_min_endpoints_of_antitone_deriv hg_diff hanti (hx dim)

/-! ## 6b. Pure-`Nat` `SBox56` + `SJet56` Leaf & Monotonicity Soundness -/

theorem sCheckQuadCert56_pos {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (hok : sCheckQuadCert56 (mkSBox56 b) root = true) :
    ∀ x, (tBox b).mem x → 0 < ff x :=
  pCheckQuadCert56_pos hv (sActiveEncl_mkSBox56_to_activeEncl hv h) (sCheckQuadCert56_imp hv hok)

theorem sCheckDualChol56_pos {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (lam1024 : Fin 6 → Nat)
    (hok : sCheckDualChol56 (mkSBox56 b) root lam1024 = true) :
    ∀ x, (tBox b).mem x → 0 < ff x := by
  have hAE := sActiveEncl_mkSBox56_to_activeEncl hv h
  have hG : ∀ i : Fin 6, (mkFlatBox56 b).getA i = true →
      ((sJetToFlatJet6 root).getG i).lo ≤ ((sJetToFlatJet6 root).getG i).hi := by
    intro i hi
    have hm := hAE.g_mem i hi
    have hle : (((sJetToFlatJet6 root).getG i).lo : ℝ) / (pS56 : ℝ) ≤
               (((sJetToFlatJet6 root).getG i).hi : ℝ) / (pS56 : ℝ) := le_trans hm.1 hm.2
    have hle' : (((sJetToFlatJet6 root).getG i).lo : ℝ) ≤ (((sJetToFlatJet6 root).getG i).hi : ℝ) :=
      by
      have hp := f56_pS_pos_R
      have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hp)
      rwa [div_mul_cancel₀ _ (ne_of_gt hp), div_mul_cancel₀ _ (ne_of_gt hp)] at h1
    exact_mod_cast hle'
  have hE : ∀ i j : Fin 6, (mkFlatBox56 b).getA i = true → (mkFlatBox56 b).getA j = true →
      ((sJetToFlatJet6 root).getE i j).lo ≤ ((sJetToFlatJet6 root).getE i j).hi := by
    intro i j hi hj
    have hm := hAE.e_mem i j hi hj (boxMidR b) (boxMidR_mem hv)
    have hle : (((sJetToFlatJet6 root).getE i j).lo : ℝ) / (pS56 : ℝ) ≤
               (((sJetToFlatJet6 root).getE i j).hi : ℝ) / (pS56 : ℝ) := le_trans hm.1 hm.2
    have hle' : (((sJetToFlatJet6 root).getE i j).lo : ℝ) ≤ (((sJetToFlatJet6 root).getE i j).hi :
      ℝ) := by
      have hp := f56_pS_pos_R
      have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hp)
      rwa [div_mul_cancel₀ _ (ne_of_gt hp), div_mul_cancel₀ _ (ne_of_gt hp)] at h1
    exact_mod_cast hle'
  obtain ⟨L, D, y, hw⟩ := sCheckDualChol56_imp hv hG hE hok
  exact verifyDualCholWitness56_pos hv hAE lam1024 L D y hw

theorem sCheckMonoDir56_sound {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (dim : Fin 6) (toHi : Bool)
    (hok : sCheckMonoDir56 (mkSBox56 b) root dim toHi = true) :
    ∀ x, (tBox b).mem x →
      ff (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) ≤
        ff x := by
  obtain ⟨hact_m, hhi_le, hlo_ge⟩ := sCheckMonoDir56_spec (mkSBox56 b) root dim toHi hok
  have hact : (mkSBox56 b).a.get dim = true := by fin_cases dim <;> exact hact_m
  have hp_eq : (sPB56 (mkSBox56 b) root).get dim =
      match dim.val with
      | 0 => (sPB56 (mkSBox56 b) root).p0 | 1 => (sPB56 (mkSBox56 b) root).p1
      | 2 => (sPB56 (mkSBox56 b) root).p2 | 3 => (sPB56 (mkSBox56 b) root).p3
      | 4 => (sPB56 (mkSBox56 b) root).p4 | _ => (sPB56 (mkSBox56 b) root).p5 := by
    fin_cases dim <;> rfl
  intro x hx
  set a : ℝ := (qrToQ (b.lo dim) : ℝ)
  set c_hi : ℝ := (qrToQ (b.hi dim) : ℝ)
  set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
  have hg_diff : ∀ t ∈ Set.Icc a c_hi, HasDerivAt g (partial1 dim ff (Function.update x dim t)) t :=
    fun t ht => f56_hasDerivAt_update h.diff2 x dim t (f56_update_mem_tBox hx dim ht)
  have hg_cont : ContinuousOn g (Set.Icc a c_hi) :=
    fun t ht => (hg_diff t ht).continuousAt.continuousWithinAt
  have hg_diffIoo : DifferentiableOn ℝ g (Set.Ioo a c_hi) :=
    fun t ht => (hg_diff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hx_mem : x dim ∈ Set.Icc a c_hi := hx dim
  have hx_upd : Function.update x dim (x dim) = x := Function.update_eq_self dim x
  cases toHi
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hderiv_nn : ∀ t ∈ Set.Ioo a c_hi, 0 ≤ deriv g t := by
      intro t ht
      rw [(hg_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hm := fqiMem_of_siMem (V2Sound.sPB56_mem (V2Sound.mkSBox56_ok hv) h
        (f56_update_mem_tBox hx dim (Set.Ioo_subset_Icc_self ht)) dim hact)
      rw [hp_eq] at hm
      have h0 : (0 : ℝ) ≤ ((siToFQI _).lo : ℝ) / (pS56 : ℝ) :=
        div_nonneg (by exact_mod_cast hlo_ge rfl) (le_of_lt f56_pS_pos_R)
      exact le_trans h0 hm.1
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a c_hi) hg_cont
      (by simpa only [interior_Icc] using hg_diffIoo)
      (by simpa only [interior_Icc] using hderiv_nn)
    have ha_mem : a ∈ Set.Icc a c_hi := ⟨le_rfl, le_trans hx_mem.1 hx_mem.2⟩
    simpa only [g, hx_upd] using hmono ha_mem hx_mem hx_mem.1
  · simp only [↓reduceIte]
    have hderiv_np : ∀ t ∈ Set.Ioo a c_hi, deriv g t ≤ 0 := by
      intro t ht
      rw [(hg_diff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hm := fqiMem_of_siMem (V2Sound.sPB56_mem (V2Sound.mkSBox56_ok hv) h
        (f56_update_mem_tBox hx dim (Set.Ioo_subset_Icc_self ht)) dim hact)
      rw [hp_eq] at hm
      have h0 : ((siToFQI _).hi : ℝ) / (pS56 : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hhi_le rfl) (le_of_lt f56_pS_pos_R)
      exact le_trans hm.2 h0
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a c_hi) hg_cont
      (by simpa only [interior_Icc] using hg_diffIoo)
      (by simpa only [interior_Icc] using hderiv_np)
    have hb_mem : c_hi ∈ Set.Icc a c_hi := ⟨le_trans hx_mem.1 hx_mem.2, le_rfl⟩
    simpa only [g, hx_upd] using hanti hx_mem hb_mem hx_mem.2

/-! ## 7. Master Recursive `checkLpTreeFlat56_sound` & `checkLpTreeFlat56_single_sound` -/

private theorem checkLpLeafFlat56_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (root cur : CBox6) (leaf : LpTreeL2Plus)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkLpLeafFlat56 mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  intro x hx
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx)]; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk x
          hx
  | quad tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx)]; exact sCheckQuadCert56_pos hv hAE hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx)]; exact sCheckDualChol56_pos hv hAE lam hchk x hx
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ |
    guardPrune =>
    simp [checkLpLeafFlat56] at hchk

private theorem f56_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact
    ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem f56_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi :
  Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i
  have hxi := hx i
  dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle := boxValid_le hv i
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · simp only [↓reduceIte] at hxi; exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem f56_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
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

private theorem f56_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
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

private theorem checkLpFlat56ConcaveSplit_sound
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
      checkLpTreeFlat56 mkDags guard symPairs cur loChild = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x)
    (ihHi : ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeFlat56 mkDags guard symPairs cur hiChild = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x) :
    ∀ (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeFlat56 mkDags guard symPairs cur
        (.concaveSplit dim tags sqrts loChild hiChild) = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  intro symPairs cur hsub hchk x hx hsym hact
  unfold checkLpTreeFlat56 at hchk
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
            obtain ⟨_, hev⟩ := hspec 0 mk F rfl rfl
            unfold checkConcaveStepFlat56 at hcstep
            cases hv : boxValidB cur.lo cur.hi with
            | false => simp [hv] at hcstep
            | true =>
              simp only [hv, ↓reduceIte] at hcstep
              cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk tags sqrts) with
              | none => rw [hr] at hcstep; cases hcstep
              | some r =>
                rw [hr] at hcstep
                have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                rw [foldI_evalLpFunI_eq_foldV2] at hfold
                have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound
                  hfold hr
                have hmin := V2Sound.sCheckConcave56_sound hAE dim hcstep x hx
                have hqr : V2Sound.qrToQ = qrToQ := funext fun q => by rw [qrToQ_def]; rfl
                rw [hqr] at hmin
                set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                have hxLo : (tBox (boxPinFace cur dim false)).mem xLo := f56_boxPinFace_mem hx dim
                  false
                have hxHi : (tBox (boxPinFace cur dim true)).mem xHi := f56_boxPinFace_mem hx dim
                  true
                have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (f56_boxPinFace_sub hv dim false y hy)
                have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
                  fun y hy => hsub y (f56_boxPinFace_sub hv dim true y hy)
                have hactLo : guardActive guard xLo := guardConcSafeB_sound guard cur dim false x
                  hx hact hgsafe
                have hactHi : guardActive guard xHi := guardConcSafeB_sound guard cur dim true x
                  hx hact hgsafe
                obtain ⟨FLo, hFLoMem, hFLoPos⟩ := ihLo (symPairs.filter (fun p => p.2 != dim))
                  (boxPinFace cur dim false) hsubLo hchkLo xLo hxLo (f56_symPairs_update_lo hsym
                    dim (hx dim).1) hactLo
                obtain ⟨FHi, hFHiMem, hFHiPos⟩ := ihHi (symPairs.filter (fun p => p.1 != dim))
                  (boxPinFace cur dim true) hsubHi hchkHi xHi hxHi (f56_symPairs_update_hi hsym
                    dim (hx dim).2) hactHi
                simp only [List.mem_singleton] at hFLoMem hFHiMem
                subst hFLoMem; subst hFHiMem
                have h1 := hff xLo (hsubLo xLo hxLo); have h2 := hff xHi (hsubHi xHi hxHi); have
                  h3 := hff x (hsub x hx)
                have hltmin : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
                exact ⟨FHi, List.mem_singleton.mpr rfl, by linarith⟩
      · cases hchk

/-- **Master Multi-DAG `Flat56` Cover Tree Soundness** (EXACT 1-word drop-in swap for
`checkLpTreeL2Plus_sound`!). -/
theorem checkLpTreeFlat56_sound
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
      checkLpTreeFlat56 mkDags guard symPairs cur tree = true →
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
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨_, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur _ hev hsub hchk x hx⟩
  | quad tags sqrts =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨_, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur _ hev hsub hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨_, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur _ hev hsub hchk x hx⟩
  | disj dagIdx leaf _ =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[dagIdx]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
      obtain ⟨_, hev⟩ := hspec dagIdx mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur leaf hev hsub hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym hact
    unfold checkLpTreeFlat56 at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp (hlo_c)
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp (hc_hi)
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
    unfold checkLpTreeFlat56 at hchk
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
              obtain ⟨_, hev⟩ := hspec 0 mk F rfl rfl
              unfold checkMonoStepFlat56 at hmstep
              cases hv : boxValidB cur.lo cur.hi with
              | false => simp [hv] at hmstep
              | true =>
                simp only [hv, ↓reduceIte] at hmstep
                cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk tags sqrts) with
                | none => rw [hr] at hmstep; cases hmstep
                | some r =>
                  rw [hr] at hmstep
                  have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                  obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                  rw [foldI_evalLpFunI_eq_foldV2] at hfold
                  have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound
                    hfold hr
                  have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
                  set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ
                    (cur.lo dim) : ℝ))
                  have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := f56_boxPinFace_mem hx dim
                    toHi
                  have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (f56_boxPinFace_sub hv dim toHi y hy)
                  set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
                  have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
                    cases toHi
                    · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact
                      f56_symPairs_update_lo hsym dim (hx dim).1
                    · simp only [nsp, ↓reduceIte] at x' ⊢; exact f56_symPairs_update_hi hsym dim (hx
                      dim).2
                  have hact' : guardActive guard x' := guardMonoSafeB_sound guard cur dim toHi x hx
                    hact hgsafe
                  obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' hchk x' hx'
                    hsym' hact'
                  simp only [List.mem_singleton] at hF'mem; subst hF'mem
                  have h1 := hff x' (hsub' x' hx'); have h2 := hff x (hsub x hx)
                  exact ⟨F', List.mem_singleton.mpr rfl, by linarith⟩
        · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    exact checkLpFlat56ConcaveSplit_sound mkDags Fs guard root hlen hspec ihLo ihHi
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym _
    unfold checkLpTreeFlat56 at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (qrVal_lt _ _).mp (hlt)
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ hchk x hx _ hact
    unfold checkLpTreeFlat56 at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hact
      linarith

/-- Single-DAG convenience corollary of `checkLpTreeFlat56_sound` (EXACT 1-word drop-in swap
for `checkLpTreeL2Plus_single_sound`!). -/
theorem checkLpTreeFlat56_single_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (guard : Option LpGuard) (root : CBox6)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkNodes] guard symPairs root tree = true) :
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
    checkLpTreeFlat56_sound [mkNodes] [F] guard root rfl hspec tree symPairs root (fun _ h => h)
      hchk x hx hsym hact
  simp only [List.mem_singleton] at hGmem; subst hGmem; exact hGpos

end Kepler.Nli.Engines.LpCompact
