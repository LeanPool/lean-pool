/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.BoxBase
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# PJet96Sound

Kepler.Nli.Engines.OxCompact.PJet96Sound — lane `kepler2-taylor-extinct-w1-w4-w6-w1`.

Standalone, zero-`TaylorSecond` / zero-`TaylorCert` / zero-`OxIsland.{Bridge,Simulate,Fuse}`
soundness engine for `OxCompact.SymK2.pCheckFuseSymK2S` in ANY dimension `n : Nat`
(unifying both 6D `OxCompact` and 2D `PJet2` with zero shard re-emission!).

Architecture:
1. `pqiMem` / `qiMem` containment for all `2^-96` packed operations (`packQI`, `roundQI`,
   `add`, `neg`, `sub`, `PQI.mul`, `SymK2.pMulS`, `pInv`/`pInvFirst`/`pInvSecond`,
   `dSqrtOK`/`pSqFactor`/`pSqSecond`, `pAtanValuePX`/`atanFirstRaw`/`pCapTight`).
2. `JetEncl96`: elementary 1D segment-`HasDerivAt` second-order jet enclosure on boxes
   `InBox c wR`. Gives `pPB_mem`, `pVB_mem`, and `pSlackOk_pos` via 1D MVT & Taylor-2.
3. Rule soundness `pRuleSymK2_sound` for all Ox tags `{0..7, 11}`, compositional walk
   `pFuseNodesSymK2S_sound`, and master `pCheckFuseSymK2S_pos_gen` (arbitrary `n : Nat`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact.PJet96

open OxI
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.SymK2
open scoped BigOperators


/-! ## 1. `2^-96` packed interval arithmetic (`pqiMem` & `qiMem`) -/

private theorem pS_pos_I : (0 : Int) < (pS : Int) := by decide
private theorem pS_pos_R : (0 : ℝ) < (pS : ℝ) := by norm_num [pS]
private theorem pD_add_one_R : ((pD : ℝ) + 1) = (pS : ℝ) := by norm_num [pD, pS]
private theorem pD_add_one_Q : ((pD : ℚ) + 1) = (pS : ℚ) := by norm_num [pD, pS]

/-- Real value of a `2^-96` packed integer `OxI.PInt`. -/
noncomputable def pintR (x : PInt) : ℝ := (x.n : ℝ) / (pS : ℝ)

theorem pintR_add (a b : PInt) : pintR (a.add b) = pintR a + pintR b := by
  unfold pintR PInt.add; push_cast; ring

theorem pintR_neg (a : PInt) : pintR a.neg = -pintR a := by
  unfold pintR PInt.neg; push_cast; ring

theorem pintR_sub (a b : PInt) : pintR (a.sub b) = pintR a - pintR b := by
  unfold pintR PInt.sub; push_cast; ring

theorem pintR_le {a b : PInt} (h : a.le b = true) : pintR a ≤ pintR b := by
  unfold PInt.le at h; rw [decide_eq_true_eq] at h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt pS_pos_R)

theorem pintR_lt {a b : PInt} (h : a.lt b = true) : pintR a < pintR b := by
  unfold PInt.lt at h; rw [decide_eq_true_eq] at h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) pS_pos_R

theorem qrVal_toQR (x : PInt) : (qrVal x.toQR : ℝ) = pintR x := by
  unfold qrVal PInt.toQR pintR; push_cast; rw [pD_add_one_R]

private theorem ediv_le_div (a b : Int) (hb : 0 < b) :
    ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private theorem div_le_neg_ediv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-Int.ediv (-a) b : Int) : ℝ) := by
  have h := ediv_le_div (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

theorem pFloor_le (n : Int) : ((pFloor n : Int) : ℝ) ≤ (n : ℝ) / (pS : ℝ) :=
  ediv_le_div n pS pS_pos_I

theorem div_le_pCeil (n : Int) : (n : ℝ) / (pS : ℝ) ≤ ((pCeil n : Int) : ℝ) :=
  div_le_neg_ediv n pS pS_pos_I

theorem half_le_cdiv2 (n : Int) : (n : ℝ) / 2 ≤ ((cdiv2 n : Int) : ℝ) :=
  div_le_neg_ediv n 2 (by omega)

/-- Real membership in a rational interval `OxI.QI`. -/
def qiMem (I : QI) (v : ℝ) : Prop :=
  (qrVal I.lo : ℝ) ≤ v ∧ v ≤ (qrVal I.hi : ℝ)

theorem pqiMem_iff_pintR (I : PQI) (v : ℝ) :
    pqiMem I v ↔ pintR I.lo ≤ v ∧ v ≤ pintR I.hi := Iff.rfl

theorem pqiMem_iff_qiMem_toQI (I : PQI) (v : ℝ) :
    pqiMem I v ↔ qiMem I.toQI v := by
  simp only [pqiMem, qiMem, PQI.toQI, qrVal_toQR, pintR]

theorem pqiMem_packQI {I : QI} {v : ℝ} (h : qiMem I v) : pqiMem (packQI I) v := by
  have hpS := pS_pos_R
  have hloI : (0 : Int) < (I.lo.d : Int) + 1 := by omega
  have hhiI : (0 : Int) < (I.hi.d : Int) + 1 := by omega
  have hloR : (0 : ℝ) < (I.lo.d : ℝ) + 1 := by exact_mod_cast hloI
  have hhiR : (0 : ℝ) < (I.hi.d : ℝ) + 1 := by exact_mod_cast hhiI
  have h1 := ediv_le_div (I.lo.n * (pS : Int)) ((I.lo.d : Int) + 1) hloI
  have h2 := div_le_neg_ediv (I.hi.n * (pS : Int)) ((I.hi.d : Int) + 1) hhiI
  push_cast at h1 h2
  obtain ⟨hv1, hv2⟩ := h
  rw [qrVal_toR] at hv1 hv2
  unfold pqiMem packQI PQI.pack
  dsimp only
  constructor
  · have h3 := div_le_div_of_nonneg_right h1 (le_of_lt hpS)
    have hrw : ((I.lo.n : ℝ) * (pS : ℝ) / ((I.lo.d : ℝ) + 1)) / (pS : ℝ) =
        (I.lo.n : ℝ) / ((I.lo.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hloR]
    linarith
  · have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hpS)
    have hrw : ((I.hi.n : ℝ) * (pS : ℝ) / ((I.hi.d : ℝ) + 1)) / (pS : ℝ) =
        (I.hi.n : ℝ) / ((I.hi.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hhiR]
    push_cast; linarith

theorem qiMem_roundQI {I : QI} {v : ℝ} (h : qiMem I v) : qiMem (roundQI I) v := by
  have hrB_I : (0 : Int) < (roundB : Int) := by decide
  have hrB_R : (0 : ℝ) < (roundB : ℝ) := by norm_num [roundB]
  have hrB_sub : ((roundB - 1 : Nat) : ℝ) + 1 = (roundB : ℝ) := by norm_num [roundB]
  have hloI : (0 : Int) < (I.lo.d : Int) + 1 := by omega
  have hhiI : (0 : Int) < (I.hi.d : Int) + 1 := by omega
  have hloR : (0 : ℝ) < (I.lo.d : ℝ) + 1 := by exact_mod_cast hloI
  have hhiR : (0 : ℝ) < (I.hi.d : ℝ) + 1 := by exact_mod_cast hhiI
  have h1 := ediv_le_div (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1) hloI
  have h2 := div_le_neg_ediv (I.hi.n * (roundB : Int)) ((I.hi.d : Int) + 1) hhiI
  push_cast at h1 h2
  obtain ⟨hv1, hv2⟩ := h
  rw [qrVal_toR] at hv1 hv2
  unfold qiMem roundQI
  dsimp only
  rw [qrVal_toR, qrVal_toR, hrB_sub]
  constructor
  · have h3 := div_le_div_of_nonneg_right h1 (le_of_lt hrB_R)
    have hrw : ((I.lo.n : ℝ) * (roundB : ℝ) / ((I.lo.d : ℝ) + 1)) / (roundB : ℝ) =
        (I.lo.n : ℝ) / ((I.lo.d : ℝ) + 1) := by field_simp [ne_of_gt hrB_R, ne_of_gt hloR]
    linarith
  · have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hrB_R)
    have hrw : ((I.hi.n : ℝ) * (roundB : ℝ) / ((I.hi.d : ℝ) + 1)) / (roundB : ℝ) =
        (I.hi.n : ℝ) / ((I.hi.d : ℝ) + 1) := by field_simp [ne_of_gt hrB_R, ne_of_gt hhiR]
    push_cast; linarith

theorem qrVal_le_packQRup (q : QR) : (qrVal q : ℝ) ≤ pintR (packQRup q) := by
  have h := pqiMem_packQI (I := QI.const q) (v := (qrVal q : ℝ)) ⟨le_rfl, le_rfl⟩
  exact h.2

theorem pqiMem_zero : pqiMem ⟨⟨0⟩, ⟨0⟩⟩ 0 := by
  unfold pqiMem; simp

theorem pqiMem_eq_zero_of_pqiZeroB {I : PQI} {v : ℝ}
    (hz : pqiZeroB I = true) (hv : pqiMem I v) : v = 0 := by
  unfold pqiZeroB at hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  unfold pqiMem at hv
  rw [hz.1, hz.2] at hv; simp at hv; linarith

theorem pqiMem_add {I J : PQI} {a b : ℝ} (ha : pqiMem I a) (hb : pqiMem J b) :
    pqiMem (I.add J) (a + b) := by
  rw [pqiMem_iff_pintR] at ha hb ⊢
  simp only [PQI.add, pintR_add]
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

theorem pqiMem_neg {I : PQI} {a : ℝ} (ha : pqiMem I a) :
    pqiMem I.neg (-a) := by
  rw [pqiMem_iff_pintR] at ha ⊢
  simp only [PQI.neg, pintR_neg]
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

theorem pqiMem_sub {I J : PQI} {a b : ℝ} (ha : pqiMem I a) (hb : pqiMem J b) :
    pqiMem (I.sub J) (a - b) := by
  rw [sub_eq_add_neg]; exact pqiMem_add ha (pqiMem_neg hb)

private theorem prod_between_corners {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hx1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    by_cases h : 0 ≤ y
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 h),
             le_trans (mul_le_mul_of_nonneg_right hx.2 h) (le_max_right _ _)⟩
    · have h' : y ≤ 0 := le_of_not_ge h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 h'),
             le_trans (mul_le_mul_of_nonpos_right hx.1 h') (le_max_left _ _)⟩
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    by_cases h : 0 ≤ a
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h),
             le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)⟩
    · have h' : a ≤ 0 := le_of_not_ge h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h'),
             le_trans (mul_le_mul_of_nonpos_left hy.1 h') (le_max_left _ _)⟩
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    by_cases h : 0 ≤ b
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h),
             le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)⟩
    · have h' : b ≤ 0 := le_of_not_ge h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h'),
             le_trans (mul_le_mul_of_nonpos_left hy.1 h') (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min ha.1 hb.1) hx1.1, le_trans hx1.2 (max_le_max ha.2 hb.2)⟩

private theorem pqi_mul_round {m M : Int} {x y : ℝ}
    (hm : ((m : Int) : ℝ) / ((pS : ℝ) * (pS : ℝ)) ≤ x * y)
    (hM : x * y ≤ ((M : Int) : ℝ) / ((pS : ℝ) * (pS : ℝ))) :
    pqiMem ⟨⟨pFloor m⟩, ⟨pCeil M⟩⟩ (x * y) := by
  have hpS := pS_pos_R
  unfold pqiMem; dsimp only
  constructor
  · have h1 := div_le_div_of_nonneg_right (pFloor_le m) (le_of_lt hpS)
    rw [div_div] at h1; exact le_trans h1 hm
  · have h2 := div_le_div_of_nonneg_right (div_le_pCeil M) (le_of_lt hpS)
    rw [div_div] at h2; exact le_trans hM h2

theorem pqiMem_mul {I J : PQI} {a b : ℝ} (ha : pqiMem I a) (hb : pqiMem J b) :
    pqiMem (I.mul J) (a * b) := by
  have hpS := pS_pos_R
  have hp2 : (0 : ℝ) < (pS : ℝ) * (pS : ℝ) := mul_pos hpS hpS
  have hc := prod_between_corners ha hb
  unfold PQI.mul; dsimp only
  refine pqi_mul_round ?_ ?_
  · refine le_trans ?_ hc.1
    push_cast [div_mul_div_comm]
    rw [le_min_iff, le_min_iff, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by simp)) (le_of_lt hp2)
  · refine le_trans hc.2 ?_
    push_cast [div_mul_div_comm]
    rw [max_le_iff, max_le_iff, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by simp)) (le_of_lt hp2)

theorem pqiMem_pMulS {I J : PQI} {a b : ℝ} (ha : pqiMem I a) (hb : pqiMem J b) :
    pqiMem (pMulS I J) (a * b) := by
  have hpS := pS_pos_R
  have hp2 : (0 : ℝ) < (pS : ℝ) * (pS : ℝ) := mul_pos hpS hpS
  have hIlo : (I.lo.n : ℝ) ≤ a * (pS : ℝ) := (div_le_iff₀ hpS).mp ha.1
  have hIhi : a * (pS : ℝ) ≤ (I.hi.n : ℝ) := (le_div_iff₀ hpS).mp ha.2
  have hJlo : (J.lo.n : ℝ) ≤ b * (pS : ℝ) := (div_le_iff₀ hpS).mp hb.1
  have hJhi : b * (pS : ℝ) ≤ (J.hi.n : ℝ) := (le_div_iff₀ hpS).mp hb.2
  have hIord : (I.lo.n : ℝ) ≤ (I.hi.n : ℝ) := le_trans hIlo hIhi
  have hJord : (J.lo.n : ℝ) ≤ (J.hi.n : ℝ) := le_trans hJlo hJhi
  have hprod : ∀ (m M : Int),
      (m : ℝ) ≤ (a * (pS : ℝ)) * (b * (pS : ℝ)) →
      (a * (pS : ℝ)) * (b * (pS : ℝ)) ≤ (M : ℝ) →
      pqiMem ⟨⟨pFloor m⟩, ⟨pCeil M⟩⟩ (a * b) := by
    intro m M hm hM
    refine pqi_mul_round ?_ ?_
    · rw [div_le_iff₀ hp2]; linarith
    · rw [le_div_iff₀ hp2]; linarith
  unfold pMulS
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have : (0 : ℝ) ≤ (J.lo.n : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) ≤ (I.lo.n : ℝ) := by exact_mod_cast h2
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (0 : ℝ) ≤ (J.lo.n : ℝ) := by exact_mod_cast h1
    have : (I.hi.n : ℝ) ≤ 0 := by exact_mod_cast h3
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (0 : ℝ) ≤ (J.lo.n : ℝ) := by exact_mod_cast h1
    have : (I.lo.n : ℝ) ≤ 0 := by exact_mod_cast (show I.lo.n ≤ 0 by omega)
    have : (0 : ℝ) ≤ (I.hi.n : ℝ) := by exact_mod_cast (show (0 : Int) ≤ I.hi.n by omega)
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (J.hi.n : ℝ) ≤ 0 := by exact_mod_cast h4
    have : (0 : ℝ) ≤ (I.lo.n : ℝ) := by exact_mod_cast h5
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (J.hi.n : ℝ) ≤ 0 := by exact_mod_cast h4
    have : (I.hi.n : ℝ) ≤ 0 := by exact_mod_cast h6
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (J.hi.n : ℝ) ≤ 0 := by exact_mod_cast h4
    have : (I.lo.n : ℝ) ≤ 0 := by exact_mod_cast (show I.lo.n ≤ 0 by omega)
    have : (0 : ℝ) ≤ (I.hi.n : ℝ) := by exact_mod_cast (show (0 : Int) ≤ I.hi.n by omega)
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (J.lo.n : ℝ) ≤ 0 := by exact_mod_cast (show J.lo.n ≤ 0 by omega)
    have : (0 : ℝ) ≤ (J.hi.n : ℝ) := by exact_mod_cast (show (0 : Int) ≤ J.hi.n by omega)
    have : (0 : ℝ) ≤ (I.lo.n : ℝ) := by exact_mod_cast h7
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (J.lo.n : ℝ) ≤ 0 := by exact_mod_cast (show J.lo.n ≤ 0 by omega)
    have : (0 : ℝ) ≤ (J.hi.n : ℝ) := by exact_mod_cast (show (0 : Int) ≤ J.hi.n by omega)
    have : (I.hi.n : ℝ) ≤ 0 := by exact_mod_cast h8
    exact hprod _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · have : (J.lo.n : ℝ) ≤ 0 := by exact_mod_cast (show J.lo.n ≤ 0 by omega)
    have : (0 : ℝ) ≤ (J.hi.n : ℝ) := by exact_mod_cast (show (0 : Int) ≤ J.hi.n by omega)
    have : (I.lo.n : ℝ) ≤ 0 := by exact_mod_cast (show I.lo.n ≤ 0 by omega)
    have : (0 : ℝ) ≤ (I.hi.n : ℝ) := by exact_mod_cast (show (0 : Int) ≤ I.hi.n by omega)
    refine hprod _ _ ?_ ?_
    · rw [Int.cast_min]; push_cast
      by_cases hb0 : 0 ≤ b * (pS : ℝ)
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    · rw [Int.cast_max]; push_cast
      by_cases hb0 : 0 ≤ b * (pS : ℝ)
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)

theorem abs_le_iabsUp {I : PQI} {v : ℝ} (hv : pqiMem I v) :
    |v| ≤ pintR (PInt.iabsUp I) := by
  have hlo : (I.lo.n : ℝ) / (pS : ℝ) ≤ v := hv.1
  have hhi : v ≤ (I.hi.n : ℝ) / (pS : ℝ) := hv.2
  unfold PInt.iabsUp pintR
  split_ifs with h
  · have h' : (I.hi.n : ℝ) ≤ -(I.lo.n : ℝ) := by exact_mod_cast h
    have hpS := pS_pos_R
    rw [abs_le]; constructor
    · dsimp only; push_cast; rw [neg_div]; linarith
    · dsimp only; push_cast
      have h2 : (I.hi.n : ℝ) / (pS : ℝ) ≤ -(I.lo.n : ℝ) / (pS : ℝ) :=
        div_le_div_of_nonneg_right h' (le_of_lt hpS)
      linarith
  · have h' : -(I.lo.n : ℝ) ≤ (I.hi.n : ℝ) := by exact_mod_cast le_of_not_ge h
    have hpS := pS_pos_R
    rw [abs_le]; constructor
    · dsimp only
      have h1 : -(I.hi.n : ℝ) / (pS : ℝ) ≤ (I.lo.n : ℝ) / (pS : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hpS)
      rw [neg_div] at h1; linarith
    · dsimp only; exact hhi

theorem mul_le_mulUp {a b : PInt} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pintR a) (hy : y ≤ pintR b) : x * y ≤ pintR (a.mulUp b) := by
  have hpS := pS_pos_R
  have h1 : x * y ≤ pintR a * pintR b := mul_le_mul hx hy hy0 (le_trans hx0 hx)
  unfold pintR at h1 ⊢
  unfold PInt.mulUp; dsimp only
  have h2 := div_le_div_of_nonneg_right (div_le_pCeil (a.n * b.n)) (le_of_lt hpS)
  push_cast at h2
  rw [div_div] at h2
  have h3 : (a.n : ℝ) / (pS : ℝ) * ((b.n : ℝ) / (pS : ℝ)) =
      (a.n : ℝ) * (b.n : ℝ) / ((pS : ℝ) * (pS : ℝ)) := by ring
  linarith

theorem half_le_halfUp {a : PInt} {x : ℝ} (hx : x ≤ pintR a) :
    (1 / 2 : ℝ) * x ≤ pintR a.halfUp := by
  have hpS := pS_pos_R
  unfold pintR at hx ⊢
  unfold PInt.halfUp; dsimp only
  have h1 := div_le_div_of_nonneg_right (half_le_cdiv2 a.n) (le_of_lt hpS)
  have h2 : (a.n : ℝ) / 2 / (pS : ℝ) = (1 / 2 : ℝ) * ((a.n : ℝ) / (pS : ℝ)) := by ring
  linarith

/-! ## 2. Inverse, Square-Root, and Wide `arctan` Interval Bounds -/

theorem qiMem_inv {I : QI} {v : ℝ} (hok : dInvOK I = true) (hv : qiMem I v) :
    v ≠ 0 ∧ qiMem I.inv v⁻¹ := by
  unfold dInvOK dPos dNeg at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hv1, hv2⟩ := hv
  rcases hok with hpos | hneg
  · have hlo_pos : (0 : ℝ) < (qrVal I.lo : ℝ) := by
      rw [qrVal_toR]; exact div_pos (by exact_mod_cast hpos) (by positivity)
    have hv_pos : 0 < v := lt_of_lt_of_le hlo_pos hv1
    have hhi_pos : (0 : ℝ) < (qrVal I.hi : ℝ) := lt_of_lt_of_le hv_pos hv2
    have hhi_ne : I.hi.n ≠ 0 := by
      intro h0; rw [qrVal_toR, h0] at hhi_pos; simp at hhi_pos
    have hlo_ne : I.lo.n ≠ 0 := ne_of_gt hpos
    refine ⟨ne_of_gt hv_pos, ?_⟩
    unfold qiMem QI.inv; dsimp only
    rw [qrVal_min, qrVal_max, qrVal_inv hlo_ne, qrVal_inv hhi_ne,
        Rat.cast_min, Rat.cast_max, Rat.cast_inv, Rat.cast_inv]
    have h1 : (qrVal I.hi : ℝ)⁻¹ ≤ v⁻¹ := (inv_le_inv₀ hhi_pos hv_pos).mpr hv2
    have h2 : v⁻¹ ≤ (qrVal I.lo : ℝ)⁻¹ := (inv_le_inv₀ hv_pos hlo_pos).mpr hv1
    exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
  · have hhi_neg : (qrVal I.hi : ℝ) < 0 := by
      rw [qrVal_toR]; exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) (by positivity)
    have hv_neg : v < 0 := lt_of_le_of_lt hv2 hhi_neg
    have hlo_neg : (qrVal I.lo : ℝ) < 0 := lt_of_le_of_lt hv1 hv_neg
    have hlo_ne : I.lo.n ≠ 0 := by
      intro h0; rw [qrVal_toR, h0] at hlo_neg; simp at hlo_neg
    have hhi_ne : I.hi.n ≠ 0 := ne_of_lt hneg
    refine ⟨ne_of_lt hv_neg, ?_⟩
    unfold qiMem QI.inv; dsimp only
    rw [qrVal_min, qrVal_max, qrVal_inv hlo_ne, qrVal_inv hhi_ne,
        Rat.cast_min, Rat.cast_max, Rat.cast_inv, Rat.cast_inv]
    have h1 : (qrVal I.hi : ℝ)⁻¹ ≤ v⁻¹ := (inv_le_inv_of_neg hhi_neg hv_neg).mpr hv2
    have h2 : v⁻¹ ≤ (qrVal I.lo : ℝ)⁻¹ := (inv_le_inv_of_neg hv_neg hlo_neg).mpr hv1
    exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩

theorem pqiMem_pInv {I : PQI} {v : ℝ} (hok : dInvOK I.toQI = true) (hv : pqiMem I v) :
    v ≠ 0 ∧ pqiMem (pInv I) v⁻¹ := by
  obtain ⟨hne, hinv⟩ := qiMem_inv hok ((pqiMem_iff_qiMem_toQI I v).mp hv)
  exact ⟨hne, pqiMem_packQI hinv⟩

theorem pqiMem_pTwo : pqiMem pTwo 2 := by
  refine pqiMem_packQI ⟨?_, ?_⟩ <;> norm_num [QI.const, dTwo, qrVal]

theorem pqiMem_pInvFirst {I : PQI} {v : ℝ} (hok : dInvOK I.toQI = true) (hv : pqiMem I v) :
    pqiMem (pInvFirst I) (-(v ^ 2)⁻¹) := by
  obtain ⟨_, hinv⟩ := pqiMem_pInv hok hv
  have hsq : -(v ^ 2)⁻¹ = -(v⁻¹ * v⁻¹) := by ring
  rw [hsq]
  exact pqiMem_neg (pqiMem_mul hinv hinv)

theorem pqiMem_pInvSecond {I : PQI} {v : ℝ} (hok : dInvOK I.toQI = true) (hv : pqiMem I v) :
    pqiMem (pInvSecond I) (2 * (v ^ 3)⁻¹) := by
  obtain ⟨_, hinv⟩ := pqiMem_pInv hok hv
  have hcube : 2 * (v ^ 3)⁻¹ = 2 * ((v⁻¹ * v⁻¹) * v⁻¹) := by ring
  rw [hcube]
  exact pqiMem_mul pqiMem_pTwo (pqiMem_mul (pqiMem_mul hinv hinv) hinv)

theorem qiMem_mul {I J : QI} {a b : ℝ} (ha : qiMem I a) (hb : qiMem J b) :
    qiMem (I.mul J) (a * b) := by
  have hc := prod_between_corners ha hb
  unfold qiMem QI.mul; dsimp only
  simp only [qrVal_min, qrVal_max, qrVal_mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact hc

theorem qiMem_scale_two {I : QI} {v : ℝ} (hv : qiMem I v) :
    qiMem (QI.scale dTwo I) (2 * v) := by
  have h2 : qiMem (QI.const dTwo) 2 := by
    unfold qiMem QI.const dTwo qrVal; norm_num
  exact qiMem_mul h2 hv

theorem sqrt_sound {I V : QI} {v : ℝ} (hok : dSqrtOK I V = true) (hv : qiMem I v) :
    0 < v ∧ qiMem V (Real.sqrt v) := by
  unfold dSqrtOK dPos at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hIpos, _⟩, hVpos⟩, _⟩, hVhi_le⟩, hlo⟩, hhi⟩ := hok
  have hIlo_pos : (0 : ℝ) < (qrVal I.lo : ℝ) := by
    rw [qrVal_toR]; exact div_pos (by exact_mod_cast hIpos) (by positivity)
  have hVlo_pos : (0 : ℝ) < (qrVal V.lo : ℝ) := by
    rw [qrVal_toR]; exact div_pos (by exact_mod_cast hVpos) (by positivity)
  have hv_pos : 0 < v := lt_of_lt_of_le hIlo_pos hv.1
  have hloR : (qrVal V.lo : ℝ) * (qrVal V.lo : ℝ) ≤ (qrVal I.lo : ℝ) := by
    have h := (qrVal_le _ _).mp hlo
    rw [qrVal_mul] at h; exact_mod_cast h
  have hhiR : (qrVal I.hi : ℝ) ≤ (qrVal V.hi : ℝ) * (qrVal V.hi : ℝ) := by
    have h := (qrVal_le _ _).mp hhi
    rw [qrVal_mul] at h; exact_mod_cast h
  have hVhi_nn : (0 : ℝ) ≤ (qrVal V.hi : ℝ) := by
    have h := (qrVal_le _ _).mp hVhi_le
    rw [qrVal_dZero] at h; exact_mod_cast h
  refine ⟨hv_pos, ?_, ?_⟩
  · rw [Real.le_sqrt (le_of_lt hVlo_pos) (le_of_lt hv_pos)]
    nlinarith [hv.1]
  · rw [Real.sqrt_le_left hVhi_nn]
    nlinarith [hv.2]

theorem pqiMem_pSqFactor {V : QI} {s : ℝ} (hok : pScaleTwoOK V = true) (hs : qiMem V s) :
    pqiMem (pSqFactor V) ((2 * s)⁻¹) :=
  (pqiMem_pInv hok (pqiMem_packQI (qiMem_scale_two hs))).2

theorem pqiMem_pSqFactorP {W : PQI} {v : ℝ} (hok : pScaleTwoPOK W = true) (hv : pqiMem W v) :
    pqiMem (pSqFactorP W) ((2 * v)⁻¹) :=
  (pqiMem_pInv hok (pqiMem_packQI (qiMem_scale_two ((pqiMem_iff_qiMem_toQI W v).mp hv)))).2

theorem pqiMem_pSqSecond {V : QI} {W : PQI} {s v : ℝ}
    (h1 : pScaleTwoOK V = true) (h2 : pScaleTwoPOK W = true)
    (hs : qiMem V s) (hv : pqiMem W v) :
    pqiMem (pSqSecond V W) (-((2 * s)⁻¹ * (2 * v)⁻¹)) :=
  pqiMem_neg (pqiMem_mul (pqiMem_pSqFactor h1 hs) (pqiMem_pSqFactorP h2 hv))

-- `atan` Horner polynomial containment in `PQI`
private theorem pqiMem_atanCoefP (k : Nat) : pqiMem (atanCoefP k) (1 / (2 * (k : ℝ) + 1)) := by
  refine pqiMem_packQI ⟨?_, ?_⟩ <;> (unfold atanCoefQI QI.const qrVal; push_cast; ring_nf; rfl)

private theorem pqiMem_atanPolyP (k m : Nat) {U : PQI} {u : ℝ} (hu : pqiMem U u) :
    pqiMem (atanPolyP k m U) (atanPolyR k m u) := by
  induction m generalizing k with
  | zero => exact pqiMem_zero
  | succ m ih =>
    unfold atanPolyP atanPolyR
    exact pqiMem_add (pqiMem_atanCoefP k) (pqiMem_mul (pqiMem_neg hu) (ih (k + 1)))

theorem pAtanLoPoly_le_arctan {s : PInt} (hs : 0 ≤ pintR s) :
    pintR (pAtanLoPoly s) ≤ Real.arctan (pintR s) := by
  have hS : pqiMem ⟨s, s⟩ (pintR s) := ⟨le_rfl, le_rfl⟩
  have hP := pqiMem_mul hS (pqiMem_atanPolyP 0 10 (pqiMem_mul hS hS))
  exact le_trans hP.1 (atanPoly10_le_arctan hs)

theorem arctan_le_pAtanHiPoly {s : PInt} (hs : 0 ≤ pintR s) :
    Real.arctan (pintR s) ≤ pintR (pAtanHiPoly s) := by
  have hS : pqiMem ⟨s, s⟩ (pintR s) := ⟨le_rfl, le_rfl⟩
  have hP := pqiMem_mul hS (pqiMem_atanPolyP 0 9 (pqiMem_mul hS hS))
  exact le_trans (arctan_le_atanPoly9 hs) hP.2

private theorem pHalfPi_bounds :
    pintR pHalfPiLoP ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ pintR pHalfPiHiP := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  constructor
  · have h : pintR pHalfPiLoP ≤ (157079632679489661923 : ℝ) / 100000000000000000000 := by
      unfold pintR pHalfPiLoP pS; norm_num
    linarith
  · have h : (314159265358979323847 : ℝ) / 200000000000000000000 ≤ pintR pHalfPiHiP := by
      unfold pintR pHalfPiHiP pS; norm_num
    linarith

private theorem recipPos_bounds {q : PInt} (hq : 0 < q.n) :
    0 ≤ pintR (pRecipPosLo q) ∧
    pintR (pRecipPosLo q) ≤ (pintR q)⁻¹ ∧
    (pintR q)⁻¹ ≤ pintR (pRecipPosHi q) := by
  have hpS := pS_pos_R
  have hqa : (q.n.natAbs : ℝ) = (q.n : ℝ) := by
    have h1 : ((q.n.natAbs : Int) : ℝ) = (q.n : ℝ) := by
      exact_mod_cast (Int.natAbs_of_nonneg (le_of_lt hq))
    simpa using h1
  have hqpos : 0 < q.n.natAbs := Int.natAbs_pos.mpr (ne_of_gt hq)
  have hqR : (0 : ℝ) < (q.n : ℝ) := by exact_mod_cast hq
  have hinv : (pintR q)⁻¹ = (pS : ℝ) / (q.n : ℝ) := by unfold pintR; rw [inv_div]
  refine ⟨?_, ?_, ?_⟩
  · unfold pintR pRecipPosLo; positivity
  · rw [hinv]; unfold pintR pRecipPosLo; dsimp only
    rw [div_le_div_iff₀ hpS hqR, Int.cast_natCast]
    have hdiv : (pS * pS / q.n.natAbs) * q.n.natAbs ≤ pS * pS := Nat.div_mul_le_self _ _
    have hdivR : ((pS * pS / q.n.natAbs : Nat) : ℝ) * (q.n.natAbs : ℝ) ≤ (pS : ℝ) * (pS : ℝ) := by
      exact_mod_cast hdiv
    rw [hqa] at hdivR; linarith
  · rw [hinv]; unfold pintR pRecipPosHi; dsimp only
    rw [div_le_div_iff₀ hqR hpS, Int.cast_natCast]
    have hdiv : pS * pS ≤ ((pS * pS + q.n.natAbs - 1) / q.n.natAbs) * q.n.natAbs := by
      have hrem := Nat.div_add_mod (pS * pS + q.n.natAbs - 1) q.n.natAbs
      have hlt := Nat.mod_lt (pS * pS + q.n.natAbs - 1) hqpos
      rw [Nat.mul_comm] at hrem; omega
    have hdivR : (pS : ℝ) * (pS : ℝ) ≤ (((pS * pS + q.n.natAbs - 1) / q.n.natAbs : Nat) : ℝ) *
      (q.n.natAbs : ℝ) := by
      exact_mod_cast hdiv
    rw [hqa] at hdivR; linarith

private theorem recipNeg_bounds {q : PInt} (hq : q.n < 0) :
    0 ≤ pintR (pRecipNegLo q) ∧
    pintR (pRecipNegLo q) ≤ -(pintR q)⁻¹ ∧
    -(pintR q)⁻¹ ≤ pintR (pRecipNegHi q) := by
  have hpS := pS_pos_R
  have hpos : 0 < (-q.n) := by omega
  have hqa : ((-q.n).natAbs : ℝ) = -(q.n : ℝ) := by
    have h1 : (((-q.n).natAbs : Int) : ℝ) = ((-q.n : Int) : ℝ) := by
      exact_mod_cast (Int.natAbs_of_nonneg (le_of_lt hpos))
    simpa using h1
  have hqpos : 0 < (-q.n).natAbs := Int.natAbs_pos.mpr (ne_of_gt hpos)
  have hqR : (0 : ℝ) < -(q.n : ℝ) := by exact_mod_cast hpos
  have hinv : -(pintR q)⁻¹ = (pS : ℝ) / (-(q.n : ℝ)) := by
    unfold pintR; rw [inv_div, div_neg]
  refine ⟨?_, ?_, ?_⟩
  · unfold pintR pRecipNegLo; positivity
  · rw [hinv]; unfold pintR pRecipNegLo; dsimp only
    rw [div_le_div_iff₀ hpS hqR, Int.cast_natCast]
    have hdiv : (pS * pS / (-q.n).natAbs) * (-q.n).natAbs ≤ pS * pS := Nat.div_mul_le_self _ _
    have hdivR : ((pS * pS / (-q.n).natAbs : Nat) : ℝ) * ((-q.n).natAbs : ℝ) ≤ (pS : ℝ) * (pS : ℝ)
      := by
      exact_mod_cast hdiv
    rw [hqa] at hdivR; linarith
  · rw [hinv]; unfold pintR pRecipNegHi; dsimp only
    rw [div_le_div_iff₀ hqR hpS, Int.cast_natCast]
    have hdiv : pS * pS ≤ ((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs) * (-q.n).natAbs := by
      have hrem := Nat.div_add_mod (pS * pS + (-q.n).natAbs - 1) (-q.n).natAbs
      have hlt := Nat.mod_lt (pS * pS + (-q.n).natAbs - 1) hqpos
      rw [Nat.mul_comm] at hrem; omega
    have hdivR : (pS : ℝ) * (pS : ℝ) ≤ (((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : Nat) : ℝ) *
      ((-q.n).natAbs : ℝ) := by
      exact_mod_cast hdiv
    rw [hqa] at hdivR; linarith

theorem pAtanLoPt_le_arctan (q : PInt) : pintR (pAtanLoPt q) ≤ Real.arctan (pintR q) := by
  unfold pAtanLoPt
  split_ifs with h1 h2 h3
  · have hq1 : (1 : ℝ) ≤ pintR q := by
      have := (qrVal_le _ _).mp h1
      have hR : (qrVal dOne : ℝ) ≤ (qrVal q.toQR : ℝ) := by exact_mod_cast this
      rw [qrVal_dOne, qrVal_toQR] at hR; push_cast at hR; exact hR
    have hq_pos : 0 < pintR q := by linarith
    have hqn : 0 < q.n := by
      by_contra h; push Not at h
      have : pintR q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (le_of_lt pS_pos_R)
      linarith
    obtain ⟨hlo0, _, hhi⟩ := recipPos_bounds hqn
    have hhi0 : 0 ≤ pintR (pRecipPosHi q) := le_trans (le_of_lt (inv_pos.mpr hq_pos)) hhi
    have hat1 : Real.arctan (pintR q)⁻¹ ≤ Real.arctan (pintR (pRecipPosHi q)) :=
      Real.arctan_strictMono.monotone hhi
    have hat2 := arctan_le_pAtanHiPoly hhi0
    have hinv := Real.arctan_inv_of_pos hq_pos
    rw [pintR_sub]; linarith [pHalfPi_bounds.1]
  · have hq0 : 0 ≤ pintR q := by
      have := (qrVal_le _ _).mp h2
      have hR : (qrVal dZero : ℝ) ≤ (qrVal q.toQR : ℝ) := by exact_mod_cast this
      rw [qrVal_dZero, qrVal_toQR] at hR; push_cast at hR; exact hR
    exact pAtanLoPoly_le_arctan hq0
  · have hq0 : pintR q ≤ 0 := by
      by_contra h; push Not at h
      have hQ : qrVal dZero ≤ qrVal q.toQR := by
        have hR : (qrVal dZero : ℝ) ≤ (qrVal q.toQR : ℝ) := by
          rw [qrVal_dZero, qrVal_toQR]; push_cast; linarith
        exact_mod_cast hR
      exact h2 ((qrVal_le _ _).mpr hQ)
    have hqn0 : 0 ≤ pintR q.neg := by rw [pintR_neg]; linarith
    have hat := arctan_le_pAtanHiPoly hqn0
    rw [pintR_neg, Real.arctan_neg] at hat
    rw [pintR_neg]; linarith
  · have hqn : q.n < 0 := by
      by_contra h; push Not at h
      have hQ : qrVal dZero ≤ qrVal q.toQR := by
        have hR : (qrVal dZero : ℝ) ≤ (qrVal q.toQR : ℝ) := by
          rw [qrVal_dZero, qrVal_toQR]; push_cast
          exact div_nonneg (by exact_mod_cast h) (le_of_lt pS_pos_R)
        exact_mod_cast hR
      exact h2 ((qrVal_le _ _).mpr hQ)
    have hq_neg : pintR q < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hqn) pS_pos_R
    obtain ⟨hlo0, hlo, _⟩ := recipNeg_bounds hqn
    have hat1 := pAtanLoPoly_le_arctan hlo0
    have hat2 : Real.arctan (pintR (pRecipNegLo q)) ≤ Real.arctan (-(pintR q)⁻¹) :=
      Real.arctan_strictMono.monotone hlo
    have hinv := Real.arctan_inv_of_neg hq_neg
    rw [Real.arctan_neg] at hat2
    unfold pAtanLoB4; rw [pintR_sub]; linarith [pHalfPi_bounds.2]

theorem arctan_le_pAtanHiPt (q : PInt) : Real.arctan (pintR q) ≤ pintR (pAtanHiPt q) := by
  unfold pAtanHiPt
  split_ifs with h1 h2 h3
  · have hq1 : (1 : ℝ) ≤ pintR q := by
      have := (qrVal_le _ _).mp h1
      have hR : (qrVal dOne : ℝ) ≤ (qrVal q.toQR : ℝ) := by exact_mod_cast this
      rw [qrVal_dOne, qrVal_toQR] at hR; push_cast at hR; exact hR
    have hq_pos : 0 < pintR q := by linarith
    have hqn : 0 < q.n := by
      by_contra h; push Not at h
      have : pintR q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (le_of_lt pS_pos_R)
      linarith
    obtain ⟨hlo0, hlo, _⟩ := recipPos_bounds hqn
    have hat1 := pAtanLoPoly_le_arctan hlo0
    have hat2 : Real.arctan (pintR (pRecipPosLo q)) ≤ Real.arctan (pintR q)⁻¹ :=
      Real.arctan_strictMono.monotone hlo
    have hinv := Real.arctan_inv_of_pos hq_pos
    rw [pintR_sub]; linarith [pHalfPi_bounds.2]
  · have hq0 : 0 ≤ pintR q := by
      have := (qrVal_le _ _).mp h2
      have hR : (qrVal dZero : ℝ) ≤ (qrVal q.toQR : ℝ) := by exact_mod_cast this
      rw [qrVal_dZero, qrVal_toQR] at hR; push_cast at hR; exact hR
    exact arctan_le_pAtanHiPoly hq0
  · have hq0 : pintR q ≤ 0 := by
      by_contra h; push Not at h
      have hQ : qrVal dZero ≤ qrVal q.toQR := by
        have hR : (qrVal dZero : ℝ) ≤ (qrVal q.toQR : ℝ) := by
          rw [qrVal_dZero, qrVal_toQR]; push_cast; linarith
        exact_mod_cast hR
      exact h2 ((qrVal_le _ _).mpr hQ)
    have hqn0 : 0 ≤ pintR q.neg := by rw [pintR_neg]; linarith
    have hat := pAtanLoPoly_le_arctan hqn0
    rw [pintR_neg, Real.arctan_neg] at hat
    rw [pintR_neg]; linarith
  · have hqn : q.n < 0 := by
      by_contra h; push Not at h
      have hQ : qrVal dZero ≤ qrVal q.toQR := by
        have hR : (qrVal dZero : ℝ) ≤ (qrVal q.toQR : ℝ) := by
          rw [qrVal_dZero, qrVal_toQR]; push_cast
          exact div_nonneg (by exact_mod_cast h) (le_of_lt pS_pos_R)
        exact_mod_cast hR
      exact h2 ((qrVal_le _ _).mpr hQ)
    have hq_neg : pintR q < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hqn) pS_pos_R
    obtain ⟨_, _, hhi⟩ := recipNeg_bounds hqn
    have hhi0 : 0 ≤ pintR (pRecipNegHi q) :=
      le_trans (neg_nonneg.mpr (inv_nonpos.mpr hq_neg.le)) hhi
    have hat1 : Real.arctan (-(pintR q)⁻¹) ≤ Real.arctan (pintR (pRecipNegHi q)) :=
      Real.arctan_strictMono.monotone hhi
    have hat2 := arctan_le_pAtanHiPoly hhi0
    have hinv := Real.arctan_inv_of_neg hq_neg
    rw [Real.arctan_neg] at hat1
    unfold pAtanHiB4; rw [pintR_sub]; linarith [pHalfPi_bounds.1]

theorem pqiMem_pAtanValuePX {V : PQI} {v : ℝ} (hv : pqiMem V v) :
    pqiMem (pAtanValuePX V) (Real.arctan v) := by
  rw [pqiMem_iff_pintR] at hv ⊢
  unfold pAtanValuePX; dsimp only
  exact ⟨le_trans (pAtanLoPt_le_arctan V.lo) (Real.arctan_strictMono.monotone hv.1),
         le_trans (Real.arctan_strictMono.monotone hv.2) (arctan_le_pAtanHiPt V.hi)⟩

theorem pqiMem_atanFirstRaw {V : QI} {v : ℝ} (hv : qiMem V v) :
    pqiMem (packQI (atanFirstRaw V)) ((1 + v ^ 2)⁻¹) := by
  have hR_ge : |v| ≤ (qrVal (atanR V) : ℝ) := by
    unfold atanR
    simp only [qrVal_max, qrVal_neg, Rat.cast_max, Rat.cast_neg]
    rw [abs_le]
    exact ⟨by linarith [hv.1, le_max_right (qrVal V.lo : ℝ) (-(qrVal V.lo : ℝ)),
              le_max_left (max (qrVal V.lo : ℝ) (-(qrVal V.lo : ℝ))) (max (qrVal V.hi : ℝ) (-(qrVal
                V.hi : ℝ)))],
           by linarith [hv.2, le_max_left (qrVal V.hi : ℝ) (-(qrVal V.hi : ℝ)),
              le_max_right (max (qrVal V.lo : ℝ) (-(qrVal V.lo : ℝ))) (max (qrVal V.hi : ℝ) (-(qrVal
                V.hi : ℝ)))]⟩
  have hsq_hi : v ^ 2 ≤ (qrVal (atanSqMax V) : ℝ) := by
    unfold atanSqMax; rw [qrVal_mul, Rat.cast_mul]
    have hle := abs_le.mp hR_ge
    nlinarith [hle.1, hle.2]
  have hsq_lo : (qrVal (atanSqMin V) : ℝ) ≤ v ^ 2 := by
    unfold atanSqMin
    split_ifs with h0
    · rw [qrVal_dZero, Rat.cast_zero]; positivity
    · simp only [Bool.and_eq_true] at h0
      rw [qrVal_min, qrVal_mul, qrVal_mul, Rat.cast_min, Rat.cast_mul, Rat.cast_mul]
      by_cases hlo : (qrVal V.lo : ℝ) ≤ 0
      · have hhi : (qrVal V.hi : ℝ) < 0 := by
          by_contra hge; push Not at hge
          have h1 : V.lo.le dZero = true := (qrVal_le _ _).mpr (by rw [qrVal_dZero]; exact_mod_cast
            hlo)
          have h2 : dZero.le V.hi = true := (qrVal_le _ _).mpr (by rw [qrVal_dZero]; exact_mod_cast
            hge)
          exact h0 ⟨h1, h2⟩
        have : (qrVal V.hi : ℝ) * (qrVal V.hi : ℝ) ≤ v ^ 2 := by nlinarith [hv.2]
        exact le_trans (min_le_right _ _) this
      · push Not at hlo
        have : (qrVal V.lo : ℝ) * (qrVal V.lo : ℝ) ≤ v ^ 2 := by nlinarith [hv.1]
        exact le_trans (min_le_left _ _) this
  have hsq_min_nn : (0 : ℝ) ≤ (qrVal (atanSqMin V) : ℝ) := by
    unfold atanSqMin; split_ifs
    · rw [qrVal_dZero]; norm_num
    · rw [qrVal_min, qrVal_mul, qrVal_mul, Rat.cast_min, Rat.cast_mul, Rat.cast_mul]
      exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hsq_max_nn : (0 : ℝ) ≤ (qrVal (atanSqMax V) : ℝ) := by
    unfold atanSqMax; rw [qrVal_mul, Rat.cast_mul]; exact mul_self_nonneg _
  have h1_max_pos : (0 : ℝ) < (qrVal (dOne.add (atanSqMax V)) : ℝ) := by
    rw [qrVal_add, qrVal_dOne, Rat.cast_add, Rat.cast_one]; linarith
  have h1_min_pos : (0 : ℝ) < (qrVal (dOne.add (atanSqMin V)) : ℝ) := by
    rw [qrVal_add, qrVal_dOne, Rat.cast_add, Rat.cast_one]; linarith
  have hne_max : (dOne.add (atanSqMax V)).n ≠ 0 := by
    intro h0; rw [qrVal_toR, h0] at h1_max_pos; simp at h1_max_pos
  have hne_min : (dOne.add (atanSqMin V)).n ≠ 0 := by
    intro h0; rw [qrVal_toR, h0] at h1_min_pos; simp at h1_min_pos
  refine pqiMem_packQI ?_
  unfold qiMem atanFirstRaw; dsimp only
  rw [qrVal_inv hne_max, qrVal_inv hne_min, qrVal_add, qrVal_add, qrVal_dOne,
      Rat.cast_inv, Rat.cast_inv, Rat.cast_add, Rat.cast_add, Rat.cast_one]
  have hv_pos : (0 : ℝ) < 1 + v ^ 2 := by positivity
  exact ⟨(inv_le_inv₀ (by linarith) hv_pos).mpr (by linarith),
         (inv_le_inv₀ hv_pos (by linarith)).mpr (by linarith)⟩

private theorem pMulLo_le (a b : PInt) : pintR (pMulLo a b) ≤ pintR a * pintR b := by
  have hpS := pS_pos_R
  unfold pMulLo pintR
  have h := div_le_div_of_nonneg_right (pFloor_le (a.n * b.n)) (le_of_lt hpS)
  push_cast at h; rw [div_div] at h
  have : (a.n : ℝ) * (b.n : ℝ) / ((pS : ℝ) * (pS : ℝ)) = (a.n : ℝ) / (pS : ℝ) * ((b.n : ℝ) / (pS :
    ℝ)) := by ring
  linarith

private theorem div_le_pQuotUp {a b : PInt} (hb : 0 < b.n) :
    pintR a / pintR b ≤ pintR (pQuotUp a b) := by
  have hpS := pS_pos_R
  have hbR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast hb
  unfold pQuotUp pintR; dsimp only
  have h := div_le_div_of_nonneg_right (div_le_neg_ediv (a.n * (pS : Int)) b.n hb) (le_of_lt hpS)
  push_cast at h ⊢
  have hrw : (a.n : ℝ) * (pS : ℝ) / (b.n : ℝ) / (pS : ℝ) = (a.n : ℝ) / (pS : ℝ) / ((b.n : ℝ) / (pS :
    ℝ)) := by
    field_simp [ne_of_gt hpS, ne_of_gt hbR]
  linarith

private theorem atan_d2_le_cap (v : ℝ) : |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ 13 / 20 := by
  have hden : (0 : ℝ) < (1 + v ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden,
      div_le_iff₀ hden]
  set t := |v|
  have ht2 : v ^ 2 = t ^ 2 := (sq_abs v).symm
  rw [ht2]
  nlinarith [sq_nonneg (t ^ 2 - 1 / 3), sq_nonneg (t - 15 / 26)]

theorem pqiMem_pCapTight {V : PQI} {v : ℝ} (hv : pqiMem V v) :
    pqiMem (pCapTight V) (-(2 * v) / (1 + v ^ 2) ^ 2) := by
  have hpS := pS_pos_R
  rw [pqiMem_iff_pintR] at hv ⊢
  unfold pCapTight; dsimp only
  rw [pintR_neg]
  suffices hB : |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ pintR (pWideB (pR V) (pSqMinLo V)) by
    exact abs_le.mp hB
  have hcap2 : (13 / 20 : ℝ) ≤ pintR pCap2 := by
    have h := pqiMem_packQI (I := QI.const dCap) (v := (13 / 20 : ℝ)) (by
      unfold qiMem QI.const dCap qrVal
      norm_num)
    exact h.2
  have hcap_bound : |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ pintR pCap2 :=
    le_trans (atan_d2_le_cap v) hcap2
  have hR_ge : |v| ≤ pintR (pR V) := by
    unfold pR
    have hmax : ∀ a b : PInt, pintR a ≤ pintR (a.max b) ∧ pintR b ≤ pintR (a.max b) := by
      intro a b; unfold PInt.max; split_ifs with h
      · exact ⟨pintR_le h, le_rfl⟩
      · unfold PInt.le at h; rw [decide_eq_true_eq] at h
        exact ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_ge h) (le_of_lt hpS)⟩
    have h1 := hmax (V.lo.max V.lo.neg) (V.hi.max V.hi.neg)
    have h2 := hmax V.lo V.lo.neg
    have h3 := hmax V.hi V.hi.neg
    rw [pintR_neg] at h2 h3
    rw [abs_le]
    exact ⟨by linarith [hv.1, h1.1, h2.2], by linarith [hv.2, h1.2, h3.1]⟩
  have hr2_le : pintR (pSqMinLo V) ≤ v ^ 2 ∧ 0 ≤ pintR (pSqMinLo V) := by
    unfold pSqMinLo
    split_ifs with h0 h1
    · exact ⟨by unfold pintR pZero; norm_num; positivity, by unfold pintR pZero; norm_num⟩
    · have hlo0 : 0 ≤ pintR V.lo := by
        have := pintR_le h1; unfold pintR pZero at this; norm_num at this; exact this
      have hml := pMulLo_le V.lo V.lo
      have h0' : 0 ≤ pintR (pMulLo V.lo V.lo) := by
        unfold pMulLo pintR pFloor
        have : 0 ≤ V.lo.n := by
          unfold PInt.le pZero at h1; rw [decide_eq_true_eq] at h1; exact h1
        have : 0 ≤ Int.ediv (V.lo.n * V.lo.n) (pS : Int) := Int.ediv_nonneg (mul_self_nonneg _)
          (le_of_lt pS_pos_I)
        exact div_nonneg (by exact_mod_cast this) (le_of_lt hpS)
      exact ⟨by nlinarith [hv.1], h0'⟩
    · have hhi0 : pintR V.hi ≤ 0 := by
        by_contra hgt; push Not at hgt
        have h1' : PInt.le pZero V.lo = false := by
          cases h : PInt.le pZero V.lo with | false => rfl | true => exact absurd h h1
        have hlo_lt : V.lo.n < 0 := by
          unfold PInt.le pZero at h1'
          exact lt_of_not_ge (of_decide_eq_false h1')
        have hhi_nn : 0 ≤ V.hi.n := by
          unfold pintR at hgt
          have hposR : (0 : ℝ) < (V.hi.n : ℝ) := by
            have := mul_pos hgt hpS
            rwa [div_mul_cancel₀ _ (ne_of_gt hpS)] at this
          have hposI : (0 : Int) < V.hi.n := by exact_mod_cast hposR
          omega
        have : (V.lo.le pZero && pZero.le V.hi) = true := by
          unfold PInt.le pZero; simp; omega
        exact h0 this
      have hml := pMulLo_le V.hi V.hi
      have h0' : 0 ≤ pintR (pMulLo V.hi V.hi) := by
        unfold pMulLo pintR pFloor
        have : 0 ≤ Int.ediv (V.hi.n * V.hi.n) (pS : Int) := Int.ediv_nonneg (mul_self_nonneg _)
          (le_of_lt pS_pos_I)
        exact div_nonneg (by exact_mod_cast this) (le_of_lt hpS)
      exact ⟨by nlinarith [hv.2], h0'⟩
  have hmin_ge : ∀ a b : PInt, |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ pintR a →
      |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ pintR b →
      |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ pintR (a.min b) := by
    intro a b ha hb; unfold PInt.min; split_ifs <;> assumption
  have hpOneR : pintR pOne = 1 := by unfold pintR pOne; exact div_self (ne_of_gt hpS)
  have h1r2_pos : 0 < (pOne.add (pSqMinLo V)).n := by
    have hgt : (0 : ℝ) < pintR (pOne.add (pSqMinLo V)) := by rw [pintR_add, hpOneR]; linarith
      [hr2_le.2]
    unfold pintR at hgt
    have hposR : (0 : ℝ) < ((pOne.add (pSqMinLo V)).n : ℝ) := by
      have := mul_pos hgt hpS
      rwa [div_mul_cancel₀ _ (ne_of_gt hpS)] at this
    exact_mod_cast hposR
  unfold pWideB
  split_ifs with hR1
  · refine hmin_ge _ _ ?_ hcap_bound
    have hR1R : pintR (pR V) ≤ 1 := by rw [← hpOneR]; exact pintR_le hR1
    have hR0 : 0 ≤ pintR (pR V) := le_trans (abs_nonneg v) hR_ge
    have hRR_nn : 0 ≤ pintR (pMulLo (pR V) (pR V)) := by
      unfold pMulLo pintR pFloor
      have : 0 ≤ Int.ediv ((pR V).n * (pR V).n) (pS : Int) := Int.ediv_nonneg (mul_self_nonneg _)
        (le_of_lt pS_pos_I)
      exact div_nonneg (by exact_mod_cast this) (le_of_lt hpS)
    have hden_n_pos : 0 < (pMulLo (pOne.add (pMulLo (pR V) (pR V))) (pOne.add (pSqMinLo V))).n := by
      have hadd_ge {t : PInt} (ht : 0 ≤ pintR t) : (pS : Int) ≤ (pOne.add t).n := by
        have h1 : (1 : ℝ) ≤ pintR (pOne.add t) := by
          rw [pintR_add, hpOneR]
          linarith only [ht]
        unfold pintR at h1
        have h2 : (pS : ℝ) ≤ ((pOne.add t).n : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hpS)
          rwa [one_mul, div_mul_cancel₀ _ (ne_of_gt hpS)] at this
        exact_mod_cast h2
      have ha := hadd_ge hRR_nn
      have hb := hadd_ge hr2_le.2
      have hmul : (pS : Int) * (pS : Int) ≤ (pOne.add (pMulLo (pR V) (pR V))).n * (pOne.add
        (pSqMinLo V)).n :=
        mul_le_mul ha hb (le_of_lt pS_pos_I) (le_trans (le_of_lt pS_pos_I) ha)
      have hdiv : (pS : Int) ≤ Int.ediv ((pOne.add (pMulLo (pR V) (pR V))).n * (pOne.add (pSqMinLo
        V)).n) (pS : Int) := by
        have := Int.ediv_le_ediv pS_pos_I hmul
        rw [Int.mul_ediv_cancel _ (ne_of_gt pS_pos_I)] at this; exact this
      exact lt_of_lt_of_le pS_pos_I hdiv
    refine le_trans ?_ (div_le_pQuotUp hden_n_pos)
    have hden_pos : 0 < pintR (pMulLo (pOne.add (pMulLo (pR V) (pR V))) (pOne.add (pSqMinLo V))) :=
      div_pos (by exact_mod_cast hden_n_pos) hpS
    have hden_le : pintR (pMulLo (pOne.add (pMulLo (pR V) (pR V))) (pOne.add (pSqMinLo V))) ≤
        (1 + pintR (pR V) ^ 2) * (1 + v ^ 2) := by
      have h1 := pMulLo_le (pOne.add (pMulLo (pR V) (pR V))) (pOne.add (pSqMinLo V))
      have h2 := pMulLo_le (pR V) (pR V)
      rw [pintR_add, pintR_add, hpOneR] at h1
      have h3 : 1 + pintR (pMulLo (pR V) (pR V)) ≤ 1 + pintR (pR V) ^ 2 := by nlinarith
      have h4 : 1 + pintR (pSqMinLo V) ≤ 1 + v ^ 2 := by linarith [hr2_le.1]
      exact le_trans h1 (mul_le_mul h3 h4 (by linarith [hr2_le.2]) (by positivity))
    have h1v2 : (0 : ℝ) < 1 + v ^ 2 := by positivity
    have h1R2 : (0 : ℝ) < 1 + pintR (pR V) ^ 2 := by positivity
    have hmono : |v| / (1 + v ^ 2) ≤ pintR (pR V) / (1 + pintR (pR V) ^ 2) := by
      rw [div_le_div_iff₀ h1v2 h1R2]
      have : |v| * pintR (pR V) ≤ 1 := by nlinarith [abs_nonneg v]
      have : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      nlinarith
    have hstep : |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ (2 * pintR (pR V)) / ((1 + pintR (pR V) ^ 2) * (1 +
      v ^ 2)) := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by
        positivity : (0 : ℝ) < (1 + v ^ 2) ^ 2)]
      have hlhs : 2 * |v| / (1 + v ^ 2) ^ 2 = 2 * (|v| / (1 + v ^ 2)) * (1 + v ^ 2)⁻¹ := by
        field_simp [ne_of_gt h1v2]
      have hrhs : 2 * pintR (pR V) / ((1 + pintR (pR V) ^ 2) * (1 + v ^ 2)) =
          2 * (pintR (pR V) / (1 + pintR (pR V) ^ 2)) * (1 + v ^ 2)⁻¹ := by
        field_simp [ne_of_gt h1R2, ne_of_gt h1v2]
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine le_trans hstep ?_
    rw [pintR_add, show pintR (pR V) + pintR (pR V) = 2 * pintR (pR V) by ring]
    exact div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  · refine hmin_ge _ _ ?_ hcap_bound
    refine le_trans ?_ (div_le_pQuotUp h1r2_pos)
    rw [hpOneR, pintR_add, hpOneR]
    have h1v2 : (0 : ℝ) < 1 + v ^ 2 := by positivity
    have hden_pos : (0 : ℝ) < 1 + pintR (pSqMinLo V) := by linarith [hr2_le.2]
    have hstep : |-(2 * v) / (1 + v ^ 2) ^ 2| ≤ 1 / (1 + v ^ 2) := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < (1 + v ^ 2) ^ 2), div_le_div_iff₀ (by positivity)
            h1v2]
      have : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      nlinarith [sq_nonneg (|v| - 1)]
    exact le_trans hstep (div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith [hr2_le.1]))

/-! ## 3. Box Enclosure `JetEncl96` via 1D Segment `HasDerivAt` -/

/-- Coordinate box `{x | ∀ i, |x i - c i| ≤ wR i}`. -/
def InBox {n : Nat} (c wR : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, |x i - c i| ≤ wR i

theorem inBox_center {n : Nat} {c wR : Fin n → ℝ} (hw : ∀ i, 0 ≤ wR i) : InBox c wR c := by
  intro i; simp [hw i]

theorem inBox_seg2 {n : Nat} {c wR a b : Fin n → ℝ} (ha : InBox c wR a) (hb : InBox c wR b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InBox c wR (fun k => a k + t * (b k - a k)) := by
  intro k
  have h1 : (a k + t * (b k - a k)) - c k = (1 - t) * (a k - c k) + t * (b k - c k) := by ring
  rw [h1]
  have h2 := abs_add_le ((1 - t) * (a k - c k)) (t * (b k - c k))
  have h1mt : |1 - t| = 1 - t := abs_of_nonneg (by linarith [ht.2])
  have ht1 : |t| = t := abs_of_nonneg ht.1
  rw [abs_mul, abs_mul, h1mt, ht1] at h2
  have h3 : (1 - t) * |a k - c k| ≤ (1 - t) * wR k := mul_le_mul_of_nonneg_left (ha k) (by linarith
    [ht.2])
  have h4 : t * |b k - c k| ≤ t * wR k := mul_le_mul_of_nonneg_left (hb k) ht.1
  linarith

theorem inBox_seg {n : Nat} {c wR x : Fin n → ℝ} (hx : InBox c wR x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InBox c wR (fun k => c k + t * (x k - c k)) :=
  inBox_seg2 (fun i => by
    simp only [sub_self, abs_zero]
    exact le_trans (abs_nonneg _) (hx i)) hx ht

/-- Second-order `2^-96` jet enclosure along every affine line segment in `InBox c wR`. -/
structure JetEncl96 {n : Nat} (c wR : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (X : PJet n) : Type where
  /-- Gradient field representing the first derivative along every segment in the input box. -/
  g : (Fin n → ℝ) → Fin n → ℝ
  /-- Symmetric Hessian field representing derivatives of the gradient along segments in the
  input box. -/
  h : (Fin n → ℝ) → Fin n → Fin n → ℝ
  hval : pqiMem X.v (f c)
  hgc : ∀ i, pqiMem (X.g i) (g c i)
  hh : ∀ x, InBox c wR x → ∀ i j, pqiMem (X.eL i j) (h x i j)
  hsym : ∀ x, InBox c wR x → ∀ i j, h x i j = h x j i
  hd1 : ∀ a b, InBox c wR a → InBox c wR b → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s => f (fun k => a k + s * (b k - a k)))
      (∑ i, g (fun k => a k + t * (b k - a k)) i * (b i - a i)) t
  hd2 : ∀ a b, InBox c wR a → InBox c wR b → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
    HasDerivAt (fun s => g (fun k => a k + s * (b k - a k)) i)
      (∑ j, h (fun k => a k + t * (b k - a k)) i j * (b j - a j)) t

-- Sum-over-`List.finRange` foldl helpers for `pSum2`, `pErr`, `pPB`
private theorem foldl_add_pintR {α : Type} (l : List α) (f : α → PInt) (init : PInt) :
    pintR (l.foldl (fun acc x => acc.add (f x)) init) =
      pintR init + (l.map (fun x => pintR (f x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, pintR_add]
    ring

private theorem finRange_sum_eq {n : Nat} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i :=
  (Fin.sum_univ_def f).symm

private theorem pPB_sum_ge {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (_hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {X : PJet n} (hE : JetEncl96 c wR f X)
    {x : Fin n → ℝ} (hx : InBox c wR x) (i : Fin n) {ξ : Fin n → ℝ} (hξ : InBox c wR ξ) :
    |∑ j : Fin n, hE.h ξ i j * (x j - c j)| ≤
      pintR ((List.finRange n).foldl (fun acc k => acc.add ((wp k).mulUp (PInt.iabsUp (X.eL i k))))
        ⟨0⟩) := by
  rw [foldl_add_pintR, show pintR ⟨0⟩ = 0 by unfold pintR; simp, zero_add, finRange_sum_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mulUp (abs_nonneg _) (abs_nonneg _) (le_trans (hx j) (hwp j))
    (abs_le_iabsUp (hE.hh ξ hξ i j))

theorem pPB_mem {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {X : PJet n} (hE : JetEncl96 c wR f X)
    {x : Fin n → ℝ} (hx : InBox c wR x) (i : Fin n) :
    pqiMem (pPB wp X i) (hE.g x i) := by
  let φ : ℝ → ℝ := fun s => hE.g (fun k => c k + s * (x k - c k)) i
  let φ' : ℝ → ℝ := fun s => ∑ j : Fin n, hE.h (fun k => c k + s * (x k - c k)) i j * (x j - c j)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht =>
    hE.hd2 c x (inBox_center hw0) hx t ht i
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht => (hderiv t
    ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1)
    hcont (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hφ0 : φ 0 = hE.g c i := by simp [φ]
  have hφ1 : φ 1 = hE.g x i := by simp [φ]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  have hξ_box : InBox c wR (fun k => c k + ξ * (x k - c k)) := inBox_seg hx ⟨le_of_lt hξ_mem.1,
    le_of_lt hξ_mem.2⟩
  have hbd := pPB_sum_ge hw0 hwp hE hx i hξ_box
  have hgc := (pqiMem_iff_pintR _ _).mp (hE.hgc i)
  rw [pqiMem_iff_pintR]
  unfold pPB; dsimp only
  rw [pintR_sub, pintR_add]
  have habs : |hE.g x i - hE.g c i| ≤
      pintR ((List.finRange n).foldl (fun acc k => acc.add ((wp k).mulUp (PInt.iabsUp (X.eL i k))))
        ⟨0⟩) := by
    rw [← hslope]; exact hbd
  rw [abs_le] at habs
  exact ⟨by linarith [hgc.1, habs.1], by linarith [hgc.2, habs.2]⟩

/-- 1D second-order Lagrange remainder on `[0, 1]` via Rolle's theorem. -/
private theorem taylor2_unit {φ φ' φ'' : ℝ → ℝ}
    (hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, φ 1 = φ 0 + φ' 0 + (1 / 2 : ℝ) * φ'' ξ := by
  let R : ℝ := φ 1 - φ 0 - φ' 0
  let ψ : ℝ → ℝ := fun t => φ 1 - φ t - (1 - t) * φ' t - (1 - t) ^ 2 * R
  have hψd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ ((1 - t) * (2 * R - φ'' t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => φ 1 - φ s) (-φ' t) t := (hd1 t ht).const_sub (φ 1)
    have h1mt : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s => (1 - s) * φ' s) ((-1) * φ' t + (1 - t) * φ'' t) t :=
      h1mt.mul (hd2 t ht)
    have h3 : HasDerivAt (fun s => (1 - s) ^ 2 * R) ((2 * (1 - t) * (-1)) * R) t := by
      have hp := (hasDerivAt_pow 2 (1 - t)).comp t h1mt
      simpa [pow_one, mul_assoc, mul_comm, mul_left_comm] using hp.mul_const R
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hψ0 : ψ 0 = 0 := by simp [ψ, R]
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := fun t ht => (hψd t
    ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1) hcont
    (by rw [hψ0, hψ1]) (fun t ht => hψd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have h1mξ : 1 - ξ ≠ 0 := by linarith [hξ.2]
  have hR : 2 * R - φ'' ξ = 0 := (mul_eq_zero.mp h0).resolve_left h1mξ
  exact ⟨ξ, hξ, by linarith⟩

/-- Exact 2nd-order Taylor identity at any point `x ∈ InBox c wR` for `JetEncl96`. -/
theorem taylor2_exact {n : Nat} {c wR : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} {X : PJet n} (hE : JetEncl96 c wR f X)
    {x : Fin n → ℝ} (hx : InBox c wR x) :
    ∃ ξ, InBox c wR ξ ∧
      f x = f c + (∑ i : Fin n, (x i - c i) * hE.g c i) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (x i - c i) * (x j - c j) * hE.h ξ i j := by
  have hc : InBox c wR c := fun i => by
    simp only [sub_self, abs_zero]
    exact le_trans (abs_nonneg _) (hx i)
  let φ : ℝ → ℝ := fun s => f (fun k => c k + s * (x k - c k))
  let φ' : ℝ → ℝ := fun s => ∑ i : Fin n, hE.g (fun k => c k + s * (x k - c k)) i * (x i - c i)
  let φ'' : ℝ → ℝ := fun s => ∑ i : Fin n, (∑ j : Fin n, hE.h (fun k => c k + s * (x k - c k)) i j *
    (x j - c j)) * (x i - c i)
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := hE.hd1 c x hc hx
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht =>
    HasDerivAt.fun_sum fun i _ => (hE.hd2 c x hc hx t ht i).mul_const (x i - c i)
  obtain ⟨ξ, hξ, htay⟩ := taylor2_unit hd1 hd2
  have hφ0 : φ 0 = f c := by simp [φ]
  have hφ1 : φ 1 = f x := by simp [φ]
  have hφ'0 : φ' 0 = ∑ i : Fin n, hE.g c i * (x i - c i) := by simp [φ']
  refine ⟨fun k => c k + ξ * (x k - c k), inBox_seg hx ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩, ?_⟩
  rw [hφ1, hφ0, hφ'0] at htay
  have hlin : (∑ i : Fin n, hE.g c i * (x i - c i)) = ∑ i : Fin n, (x i - c i) * hE.g c i :=
    Finset.sum_congr rfl fun i _ => by ring
  have hquad : φ'' ξ = ∑ i : Fin n, ∑ j : Fin n, (x i - c i) * (x j - c j) * hE.h (fun k => c k + ξ
    * (x k - c k)) i j := by
    dsimp only [φ'']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, hquad] at htay
  exact htay

theorem pInfl_bound {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {X : PJet n} (hE : JetEncl96 c wR f X)
    {x : Fin n → ℝ} (hx : InBox c wR x) :
    |f x - f c| ≤ pintR (pInfl wp X) := by
  let φ : ℝ → ℝ := fun s => f (fun k => c k + s * (x k - c k))
  let φ' : ℝ → ℝ := fun s => ∑ i : Fin n, hE.g (fun k => c k + s * (x k - c k)) i * (x i - c i)
  let φ'' : ℝ → ℝ := fun s => ∑ i : Fin n, (∑ j : Fin n, hE.h (fun k => c k + s * (x k - c k)) i j *
    (x j - c j)) * (x i - c i)
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := hE.hd1 c x (inBox_center hw0) hx
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht =>
    HasDerivAt.fun_sum fun i _ => (hE.hd2 c x (inBox_center hw0) hx t ht i).mul_const (x i - c i)
  obtain ⟨ξ, hξ, htay⟩ := taylor2_unit hd1 hd2
  have hφ0 : φ 0 = f c := by simp [φ]
  have hφ1 : φ 1 = f x := by simp [φ]
  have hφ'0 : φ' 0 = ∑ i : Fin n, hE.g c i * (x i - c i) := by simp [φ']
  rw [hφ1, hφ0, hφ'0] at htay
  have hξ_box : InBox c wR (fun k => c k + ξ * (x k - c k)) := inBox_seg hx ⟨le_of_lt hξ.1, le_of_lt
    hξ.2⟩
  -- Bound linear term by `pSum2 wp X`
  have hlin : |∑ i : Fin n, hE.g c i * (x i - c i)| ≤ pintR (pSum2 wp X) := by
    unfold pSum2
    rw [foldl_add_pintR, show pintR ⟨0⟩ = 0 by unfold pintR; simp, zero_add, finRange_sum_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mulUp (abs_nonneg _) (abs_nonneg _) (le_trans (hx i) (hwp i)) (abs_le_iabsUp
      (hE.hgc i))
  -- Bound quadratic term by `(1/2) * pErr wp X`
  have hquad : |φ'' ξ| ≤ pintR (pErr wp X) := by
    unfold pErr
    rw [foldl_add_pintR, show pintR ⟨0⟩ = 0 by unfold pintR; simp, zero_add, finRange_sum_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mulUp (abs_nonneg _) (abs_nonneg _) (le_trans (hx i) (hwp i))
      (pPB_sum_ge hw0 hwp hE hx i hξ_box)
  have hquad_half : |(1 / 2 : ℝ) * φ'' ξ| ≤ pintR (pErr wp X).halfUp := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact half_le_halfUp hquad
  unfold pInfl; rw [pintR_add]
  have hdiff : f x - f c = (∑ i : Fin n, hE.g c i * (x i - c i)) + (1 / 2 : ℝ) * φ'' ξ := by
    linarith
  rw [hdiff]
  exact le_trans (abs_add_le _ _) (add_le_add hlin hquad_half)

theorem pVB_mem {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {X : PJet n} (hE : JetEncl96 c wR f X)
    {x : Fin n → ℝ} (hx : InBox c wR x) :
    pqiMem (pVB wp X) (f x) := by
  have hinfl := abs_le.mp (pInfl_bound hw0 hwp hE hx)
  have hvc := (pqiMem_iff_pintR _ _).mp hE.hval
  rw [pqiMem_iff_pintR]; unfold pVB; dsimp only; rw [pintR_sub, pintR_add]
  exact ⟨by linarith, by linarith⟩

theorem pSlackOk_pos {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {X : PJet n} (hE : JetEncl96 c wR f X)
    (hok : pSlackOk wp X = true) {x : Fin n → ℝ} (hx : InBox c wR x) :
    0 < f x := by
  have hlt := pintR_lt hok
  have hinfl := (abs_le.mp (pInfl_bound hw0 hwp hE hx)).1
  have hvc := ((pqiMem_iff_pintR _ _).mp hE.hval).1
  linarith

/-! ## 4. Per-Rule Soundness (`tags {0..7, 11}`) -/

/-- Enclose a constant function with zero gradient and Hessian. -/
noncomputable def jetEncl_const {n : Nat} {c wR : Fin n → ℝ} {v : ℝ} {X : PJet n}
    (hv : pqiMem X.v v) (hg : ∀ i, pqiMem (X.g i) 0) (he : ∀ i j, pqiMem (X.eL i j) 0) :
    JetEncl96 c wR (fun _ => v) X :=
  { g := fun _ _ => 0
    h := fun _ _ _ => 0
    hval := hv
    hgc := hg
    hh := fun _ _ i j => he i j
    hsym := fun _ _ _ _ => rfl
    hd1 := fun _ _ _ _ t _ => by simpa using hasDerivAt_const t v
    hd2 := fun _ _ _ _ t _ _ => by simpa using hasDerivAt_const t (0 : ℝ) }

/-- Enclose the constant function taking the given exact rational value. -/
noncomputable def jetEncl_dRat {n : Nat} {c wR : Fin n → ℝ} (q : QR) :
    JetEncl96 c wR (fun _ => (qrVal q : ℝ)) (packJet (dRat (n := n) q)) := by
  refine jetEncl_const ?_ ?_ ?_
  · exact pqiMem_packQI (qiMem_roundQI ⟨le_rfl, le_rfl⟩)
  · intro i
    refine pqiMem_packQI (qiMem_roundQI ?_)
    unfold qiMem dZeroI QI.const
    rw [qrVal_dZero]
    norm_num
  · intro i j
    have h0 : pqiMem (packQI (roundQI dZeroI)) 0 :=
      pqiMem_packQI (qiMem_roundQI (by unfold qiMem dZeroI QI.const; rw [qrVal_dZero]; norm_num))
    unfold PJet.eL; split_ifs <;> exact h0

/-- Enclose a coordinate projection with its unit gradient. -/
noncomputable def jetEncl_coord {n : Nat} {c wR : Fin n → ℝ} (cq : QR) (a : Fin n)
    (hc : c a = (qrVal cq : ℝ)) :
    JetEncl96 c wR (fun x => x a)
      (packJet (dCoordK (n := n) cq (fun m => if m.val = a.val then QI.const dOne else dZeroI))) :=
        by
  have h0 : pqiMem (packQI (roundQI dZeroI)) 0 :=
    pqiMem_packQI (qiMem_roundQI (by unfold qiMem dZeroI QI.const; rw [qrVal_dZero]; norm_num))
  have h1 : pqiMem (packQI (roundQI (QI.const dOne))) 1 :=
    pqiMem_packQI (qiMem_roundQI (by unfold qiMem QI.const; rw [qrVal_dOne]; norm_num))
  refine
    { g := fun _ i => if i = a then 1 else 0
      h := fun _ _ _ => 0
      hval := by rw [hc]; exact pqiMem_packQI (qiMem_roundQI ⟨le_rfl, le_rfl⟩)
      hgc := fun i => by
        dsimp only [packJet, dCoordK]
        by_cases hi : i = a
        · subst hi; simp [h1]
        · have hne : i.val ≠ a.val := fun hv => hi (Fin.ext hv)
          simp [hi, hne, h0]
      hh := fun _ _ i j => by unfold PJet.eL; split_ifs <;> exact h0
      hsym := fun _ _ _ _ => rfl
      hd1 := fun p q _ _ t _ => by
        have hsum : (∑ i : Fin n, (if i = a then (1 : ℝ) else 0) * (q i - p i)) = q a - p a := by
          simp
        rw [hsum]
        simpa using ((hasDerivAt_id t).mul_const (q a - p a)).const_add (p a)
      hd2 := fun _ _ _ _ t _ i => by simpa using hasDerivAt_const t (if i = a then (1 : ℝ) else 0) }

/-- Lift the sum rule to the packed value and derivative enclosures. -/
noncomputable def jetEncl_add {n : Nat} {c wR : Fin n → ℝ} {fA fB : (Fin n → ℝ) → ℝ} {A B : PJet n}
    (hA : JetEncl96 c wR fA A) (hB : JetEncl96 c wR fB B) :
    JetEncl96 c wR (fun x => fA x + fB x) (pAddJet A B) :=
  { g := fun x i => hA.g x i + hB.g x i
    h := fun x i j => hA.h x i j + hB.h x i j
    hval := pqiMem_add hA.hval hB.hval
    hgc := fun i => pqiMem_add (hA.hgc i) (hB.hgc i)
    hh := fun x hx i j => by
      have ha := hA.hh x hx i j; have hb := hB.hh x hx i j
      unfold PJet.eL at ha hb ⊢; unfold pAddJet; split_ifs at ha hb ⊢ <;> exact pqiMem_add ha hb
    hsym := fun x hx i j => by rw [hA.hsym x hx i j, hB.hsym x hx i j]
    hd1 := fun a b ha hb t ht => by
      have h := (hA.hd1 a b ha hb t ht).add (hB.hd1 a b ha hb t ht)
      exact h.congr_deriv (by simp only [← Finset.sum_add_distrib, add_mul])
    hd2 := fun a b ha hb t ht i => by
      have h := (hA.hd2 a b ha hb t ht i).add (hB.hd2 a b ha hb t ht i)
      exact h.congr_deriv (by simp only [← Finset.sum_add_distrib, add_mul]) }

/-- Lift the difference rule to the packed value and derivative enclosures. -/
noncomputable def jetEncl_sub {n : Nat} {c wR : Fin n → ℝ} {fA fB : (Fin n → ℝ) → ℝ} {A B : PJet n}
    (hA : JetEncl96 c wR fA A) (hB : JetEncl96 c wR fB B) :
    JetEncl96 c wR (fun x => fA x - fB x) (pSubJet A B) :=
  { g := fun x i => hA.g x i - hB.g x i
    h := fun x i j => hA.h x i j - hB.h x i j
    hval := pqiMem_sub hA.hval hB.hval
    hgc := fun i => pqiMem_sub (hA.hgc i) (hB.hgc i)
    hh := fun x hx i j => by
      have ha := hA.hh x hx i j; have hb := hB.hh x hx i j
      unfold PJet.eL at ha hb ⊢; unfold pSubJet; split_ifs at ha hb ⊢ <;> exact pqiMem_sub ha hb
    hsym := fun x hx i j => by rw [hA.hsym x hx i j, hB.hsym x hx i j]
    hd1 := fun a b ha hb t ht => by
      have h := (hA.hd1 a b ha hb t ht).sub (hB.hd1 a b ha hb t ht)
      exact h.congr_deriv (by simp only [← Finset.sum_sub_distrib, sub_mul])
    hd2 := fun a b ha hb t ht i => by
      have h := (hA.hd2 a b ha hb t ht i).sub (hB.hd2 a b ha hb t ht i)
      exact h.congr_deriv (by simp only [← Finset.sum_sub_distrib, sub_mul]) }

theorem const_of_pjConstB {n : Nat} {c wR : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} {X : PJet n}
    (hE : JetEncl96 c wR f X) (hC : pjConstB X = true) :
    (∀ x, InBox c wR x → ∀ i, hE.g x i = 0) ∧ (∀ x, InBox c wR x → f x = f c) := by
  unfold pjConstB at hC
  simp only [Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨hg0, he0⟩ := hC
  have hgc0 : ∀ i, hE.g c i = 0 := fun i =>
    pqiMem_eq_zero_of_pqiZeroB (hg0 i (List.mem_finRange i)) (hE.hgc i)
  have hh0 : ∀ x, InBox c wR x → ∀ i j, hE.h x i j = 0 := by
    intro x hx i j
    have hz : pqiZeroB (X.eL i j) = true := by
      unfold PJet.eL; split_ifs
      · exact he0 i (List.mem_finRange i) j (List.mem_finRange j)
      · exact he0 j (List.mem_finRange j) i (List.mem_finRange i)
    exact pqiMem_eq_zero_of_pqiZeroB hz (hE.hh x hx i j)
  have hg_all : ∀ x, InBox c wR x → ∀ i, hE.g x i = 0 := by
    intro x hx i
    have hc : InBox c wR c := fun k => by
      simp only [sub_self, abs_zero]
      exact le_trans (abs_nonneg _) (hx k)
    let φ : ℝ → ℝ := fun s => hE.g (fun k => c k + s * (x k - c k)) i
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht => by
      have h := hE.hd2 c x hc hx t ht i
      have hz : (∑ j : Fin n, hE.h (fun k => c k + t * (x k - c k)) i j * (x j - c j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hh0 _ (inBox_seg hx ht) i j, zero_mul]
      rwa [hz] at h
    have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht => (hd t
      ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) (by norm_num : (0 : ℝ) < 1)
      hcont (fun t ht => hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have h0 : φ 0 = 0 := by simpa [φ] using hgc0 i
    have h1 : φ 1 = hE.g x i := by simp [φ]
    rw [h1, h0] at hslope; linarith
  have hf_all : ∀ x, InBox c wR x → f x = f c := by
    intro x hx
    have hc : InBox c wR c := fun k => by
      simp only [sub_self, abs_zero]
      exact le_trans (abs_nonneg _) (hx k)
    let φ : ℝ → ℝ := fun s => f (fun k => c k + s * (x k - c k))
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht => by
      have h := hE.hd1 c x hc hx t ht
      have hz : (∑ i : Fin n, hE.g (fun k => c k + t * (x k - c k)) i * (x i - c i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hg_all _ (inBox_seg hx ht) i, zero_mul]
      rwa [hz] at h
    have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht => (hd t
      ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) (by norm_num : (0 : ℝ) < 1)
      hcont (fun t ht => hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have h0 : φ 0 = f c := by simp [φ]
    have h1 : φ 1 = f x := by simp [φ]
    rw [h1, h0] at hslope; linarith
  exact ⟨hg_all, hf_all⟩

/-- Enclose the product when the second jet is a certified constant. -/
noncomputable def jetEncl_mulK {n : Nat} {c wR : Fin n → ℝ} {fA fB : (Fin n → ℝ) → ℝ} {A B : PJet n}
    (hA : JetEncl96 c wR fA A) (hB : JetEncl96 c wR fB B) (hCB : pjConstB B = true) :
    JetEncl96 c wR (fun x => fA x * fB x) (pMulJetK A B) := by
  have hconst := const_of_pjConstB hB hCB
  have hBg := hconst.1
  have hBf := hconst.2
  refine
    { g := fun x i => fB c * hA.g x i
      h := fun x i j => fB c * hA.h x i j
      hval := pqiMem_pMulS hA.hval hB.hval
      hgc := fun i => pqiMem_pMulS hB.hval (hA.hgc i)
      hh := fun x hx i j => by
        have ha := hA.hh x hx i j
        unfold PJet.eL at ha ⊢; unfold pMulJetK
        split_ifs at ha ⊢ with hji
        · dsimp only; simp only [hji, ↓reduceIte]; exact pqiMem_pMulS hB.hval ha
        · dsimp only
          have hij : i ≤ j := le_of_lt (lt_of_not_ge hji)
          simp only [hij, ↓reduceIte]
          exact pqiMem_pMulS hB.hval ha
      hsym := fun x hx i j => by rw [hA.hsym x hx i j]
      hd1 := fun a b ha hb t ht => by
        have hseg := inBox_seg2 ha hb ht
        have h := (hA.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
        refine h.congr_deriv ?_
        have hzB : (∑ i : Fin n, hB.g (fun k => a k + t * (b k - a k)) i * (b i - a i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hBg _ hseg i, zero_mul]
        rw [hzB, mul_zero, add_zero, hBf _ hseg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      hd2 := fun a b ha hb t ht i => by
        have h := (hA.hd2 a b ha hb t ht i).const_mul (fB c)
        exact h.congr_deriv (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring)
          }

/-- Enclose the product of two jets with the box widths bounded by fixed-point values. -/
noncomputable def jetEncl_mulS {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {fA fB : (Fin n → ℝ) → ℝ} {A B : PJet n}
    (hA : JetEncl96 c wR fA A) (hB : JetEncl96 c wR fB B) :
    JetEncl96 c wR (fun x => fA x * fB x) (pMulJetS wp A B) :=
  { g := fun x i => fA x * hB.g x i + fB x * hA.g x i
    h := fun x i j =>
      fA x * hB.h x i j + hB.g x i * hA.g x j + (fB x * hA.h x i j + hA.g x i * hB.g x j)
    hval := pqiMem_pMulS hA.hval hB.hval
    hgc := fun i => pqiMem_add (pqiMem_pMulS hA.hval (hB.hgc i)) (pqiMem_pMulS hB.hval (hA.hgc i))
    hh := fun x hx i j => by
      have hVA := pVB_mem hw0 hwp hA hx
      have hVB := pVB_mem hw0 hwp hB hx
      have hPAi := pPB_mem hw0 hwp hA hx i
      have hPAj := pPB_mem hw0 hwp hA hx j
      have hPBi := pPB_mem hw0 hwp hB hx i
      have hPBj := pPB_mem hw0 hwp hB hx j
      have hAe := hA.hh x hx i j
      have hBe := hB.hh x hx i j
      unfold PJet.eL at hAe hBe ⊢; unfold pMulJetS
      split_ifs at hAe hBe ⊢ with hji
      · dsimp only; simp only [hji, ↓reduceIte]
        exact pqiMem_add (pqiMem_add (pqiMem_pMulS hVA hBe) (pqiMem_pMulS hPBi hPAj))
          (pqiMem_add (pqiMem_pMulS hVB hAe) (pqiMem_pMulS hPAi hPBj))
      · dsimp only
        have hij : i ≤ j := le_of_lt (lt_of_not_ge hji)
        simp only [hij, ↓reduceIte]
        have hstep := pqiMem_add (pqiMem_add (pqiMem_pMulS hVA hBe) (pqiMem_pMulS hPBj hPAi))
          (pqiMem_add (pqiMem_pMulS hVB hAe) (pqiMem_pMulS hPAj hPBi))
        convert hstep using 1; ring
    hsym := fun x hx i j => by rw [hA.hsym x hx i j, hB.hsym x hx i j]; ring
    hd1 := fun a b ha hb t ht => by
      have h := (hA.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
      refine h.congr_deriv ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    hd2 := fun a b ha hb t ht i => by
      have h1 := (hA.hd1 a b ha hb t ht).mul (hB.hd2 a b ha hb t ht i)
      have h2 := (hB.hd1 a b ha hb t ht).mul (hA.hd2 a b ha hb t ht i)
      refine (h1.add h2).congr_deriv ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring }

/-- Generic 1D unary chain rule `ψ ∘ f` for `JetEncl96`. -/
noncomputable def jetEncl_comp_unary {n : Nat} {c wR : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} {A R : PJet n}
    (hA : JetEncl96 c wR f A)
    (ψ ψ' ψ'' : ℝ → ℝ)
    (hdψ : ∀ x, InBox c wR x → HasDerivAt ψ (ψ' (f x)) (f x))
    (hdψ' : ∀ x, InBox c wR x → HasDerivAt ψ' (ψ'' (f x)) (f x))
    (hv : pqiMem R.v (ψ (f c)))
    (hg : ∀ i, pqiMem (R.g i) (ψ' (f c) * hA.g c i))
    (he : ∀ x, InBox c wR x → ∀ i j,
      pqiMem (R.eL i j) (ψ'' (f x) * hA.g x j * hA.g x i + ψ' (f x) * hA.h x i j)) :
    JetEncl96 c wR (fun x => ψ (f x)) R :=
  { g := fun x i => ψ' (f x) * hA.g x i
    h := fun x i j => ψ'' (f x) * hA.g x j * hA.g x i + ψ' (f x) * hA.h x i j
    hval := hv
    hgc := hg
    hh := he
    hsym := fun x hx i j => by rw [hA.hsym x hx i j]; ring
    hd1 := fun a b ha hb t ht => by
      have hseg := inBox_seg2 ha hb ht
      have h := (hdψ _ hseg).comp t (hA.hd1 a b ha hb t ht)
      refine h.congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    hd2 := fun a b ha hb t ht i => by
      have hseg := inBox_seg2 ha hb ht
      have h1 := (hdψ' _ hseg).comp t (hA.hd1 a b ha hb t ht)
      have h2 := h1.mul (hA.hd2 a b ha hb t ht i)
      refine h2.congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring }

/-- Lift reciprocal differentiation to the packed enclosures when the argument is in its
verified domain. -/
noncomputable def jetEncl_inv {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {A : PJet n} (hA : JetEncl96 c wR f A)
    (hok1 : dInvOK A.toJet.v = true) (hok2 : dInvOK (pVB wp A).toQI = true) :
    JetEncl96 c wR (fun x => (f x)⁻¹) (pInvJetS wp A) := by
  have hfc := pqiMem_pInv hok1 hA.hval
  have hfc1 := pqiMem_pInvFirst hok1 hA.hval
  refine jetEncl_comp_unary hA (fun y => y⁻¹) (fun y => -(y ^ 2)⁻¹) (fun y => 2 * (y ^ 3)⁻¹) ?_ ?_
    ?_ ?_ ?_
  · intro x hx
    have hne := (pqiMem_pInv hok2 (pVB_mem hw0 hwp hA hx)).1
    exact hasDerivAt_inv hne
  · intro x hx
    have hne := (pqiMem_pInv hok2 (pVB_mem hw0 hwp hA hx)).1
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * f x) (f x) := by
      simpa [pow_one] using hasDerivAt_pow 2 (f x)
    have hi := hp.inv (pow_ne_zero 2 hne)
    exact hi.neg.congr_deriv (by field_simp [hne])
  · exact hfc.2
  · intro i; exact pqiMem_pMulS hfc1 (hA.hgc i)
  · intro x hx i j
    have hVB := pVB_mem hw0 hwp hA hx
    have h1 := pqiMem_pInvFirst hok2 hVB
    have h2 := pqiMem_pInvSecond hok2 hVB
    have hPAi := pPB_mem hw0 hwp hA hx i
    have hPAj := pPB_mem hw0 hwp hA hx j
    have hAe := hA.hh x hx i j
    unfold PJet.eL at hAe ⊢; unfold pInvJetS
    split_ifs at hAe ⊢ with hji
    · dsimp only; exact pqiMem_add (pqiMem_pMulS (pqiMem_pMulS h2 hPAj) hPAi) (pqiMem_pMulS h1 hAe)
    · dsimp only
      have hstep := pqiMem_add (pqiMem_pMulS (pqiMem_pMulS h2 hPAi) hPAj) (pqiMem_pMulS h1 hAe)
      convert hstep using 1; ring

/-- Lift square-root differentiation to the packed enclosures using the verified root bound. -/
noncomputable def jetEncl_sqrt {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {A : PJet n} {V1 V2 : QI} (hA : JetEncl96 c wR f A)
    (hok1 : dSqrtOK A.toJet.v V1 = true) (hok2 : dSqrtOK (pVB wp A).toQI V2 = true)
    (hs1 : pScaleTwoOK V1 = true) (hs2 : pScaleTwoOK V2 = true) (hs3 : pScaleTwoPOK (pVB wp A) =
      true) :
    JetEncl96 c wR (fun x => Real.sqrt (f x)) (pSqrtJetS wp V1 V2 A) := by
  have hfc := sqrt_sound hok1 ((pqiMem_iff_qiMem_toQI A.v (f c)).mp hA.hval)
  have hfc1 := pqiMem_pSqFactor hs1 hfc.2
  refine jetEncl_comp_unary hA Real.sqrt (fun y => (2 * Real.sqrt y)⁻¹)
      (fun y => -((2 * Real.sqrt y)⁻¹ * (2 * y)⁻¹)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hpos := (sqrt_sound hok2 ((pqiMem_iff_qiMem_toQI _ _).mp (pVB_mem hw0 hwp hA hx))).1
    exact (Real.hasDerivAt_sqrt (ne_of_gt hpos)).congr_deriv (by rw [one_div])
  · intro x hx
    have hpos := (sqrt_sound hok2 ((pqiMem_iff_qiMem_toQI _ _).mp (pVB_mem hw0 hwp hA hx))).1
    have hs_pos : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (f x) * Real.sqrt (f x) = f x := Real.mul_self_sqrt (le_of_lt hpos)
    have h2s : HasDerivAt (fun y : ℝ => 2 * Real.sqrt y) (2 * (1 / (2 * Real.sqrt (f x)))) (f x) :=
      (Real.hasDerivAt_sqrt (ne_of_gt hpos)).const_mul 2
    have hinv := (hasDerivAt_inv (show 2 * Real.sqrt (f x) ≠ 0 by positivity)).comp (f x) h2s
    refine hinv.congr_deriv ?_
    have hs_ne : Real.sqrt (f x) ≠ 0 := ne_of_gt hs_pos
    have hf_ne : f x ≠ 0 := ne_of_gt hpos
    field_simp [hs_ne, hf_ne]
    nlinarith [hsq]
  · exact pqiMem_packQI hfc.2
  · intro i; exact pqiMem_pMulS hfc1 (hA.hgc i)
  · intro x hx i j
    have hVB := pVB_mem hw0 hwp hA hx
    have hfx := sqrt_sound hok2 ((pqiMem_iff_qiMem_toQI _ _).mp hVB)
    have h1 := pqiMem_pSqFactor hs2 hfx.2
    have h2 := pqiMem_pSqSecond hs2 hs3 hfx.2 hVB
    have hPAi := pPB_mem hw0 hwp hA hx i
    have hPAj := pPB_mem hw0 hwp hA hx j
    have hAe := hA.hh x hx i j
    unfold PJet.eL at hAe ⊢; unfold pSqrtJetS
    split_ifs at hAe ⊢ with hji
    · dsimp only; exact pqiMem_add (pqiMem_pMulS (pqiMem_pMulS h2 hPAj) hPAi) (pqiMem_pMulS h1 hAe)
    · dsimp only
      have hstep := pqiMem_add (pqiMem_pMulS (pqiMem_pMulS h2 hPAi) hPAj) (pqiMem_pMulS h1 hAe)
      convert hstep using 1; ring

/-- Enclose the arctangent of a function and its first two derivatives. -/
noncomputable def jetEncl_atan {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {f : (Fin n → ℝ) → ℝ} {A : PJet n} (hA : JetEncl96 c wR f A) :
    JetEncl96 c wR (fun x => Real.arctan (f x)) (pAtanNativeJetSX wp A) := by
  have hfc1 := pqiMem_atanFirstRaw ((pqiMem_iff_qiMem_toQI A.v (f c)).mp hA.hval)
  refine jetEncl_comp_unary hA Real.arctan (fun y => (1 + y ^ 2)⁻¹)
      (fun y => -(2 * y) / (1 + y ^ 2) ^ 2) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact (Real.hasDerivAt_arctan (f x)).congr_deriv (by rw [one_div])
  · intro x _
    have hden : (1 + (f x) ^ 2 : ℝ) ≠ 0 := by positivity
    have hp : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * f x) (f x) := by
      simpa [pow_one] using (hasDerivAt_pow 2 (f x)).const_add (1 : ℝ)
    exact ((hasDerivAt_inv hden).comp (f x) hp).congr_deriv (by field_simp [hden])
  · exact pqiMem_pAtanValuePX hA.hval
  · intro i; exact pqiMem_pMulS hfc1 (hA.hgc i)
  · intro x hx i j
    have hVB := pVB_mem hw0 hwp hA hx
    have h1 := pqiMem_atanFirstRaw ((pqiMem_iff_qiMem_toQI _ _).mp hVB)
    have h2 := pqiMem_pCapTight hVB
    have hPAi := pPB_mem hw0 hwp hA hx i
    have hPAj := pPB_mem hw0 hwp hA hx j
    have hAe := hA.hh x hx i j
    unfold PJet.eL at hAe ⊢; unfold pAtanNativeJetSX pAtanNativeJetTS
    split_ifs at hAe ⊢ with hji
    · dsimp only; exact pqiMem_add (pqiMem_pMulS (pqiMem_pMulS h2 hPAj) hPAi) (pqiMem_pMulS h1 hAe)
    · dsimp only
      have hstep := pqiMem_add (pqiMem_pMulS (pqiMem_pMulS h2 hPAi) hPAj) (pqiMem_pMulS h1 hAe)
      convert hstep using 1; ring

/-! ## 5. Full Rule, Walk, and Master Positivity Soundness (`any n : Nat`) -/

/-- Vocabulary guard: every node in `nodes` uses only tags `{0..7, 11}`. -/
def isOxTag (op : Nat) : Prop :=
  op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 11

/-- Tag-7 soundness condition linking `lit7` (`PJet n`) to `lit7R` (`ℝ`). -/
def Lit7Sound {n : Nat} (lit7 : NNode n → Option (PJet n)) (lit7R : Nat → Option ℝ) : Prop :=
  ∀ (nd : NNode n) (R : PJet n), nd.op = 7 → lit7 nd = some R →
    ∃ v : ℝ, lit7R nd.a = some v ∧ pqiMem R.v v ∧
      (∀ i, pqiMem (R.g i) 0) ∧ (∀ i j, pqiMem (R.eL i j) 0)

/-- Pairwise alignment between a real function stack `fs` and a `PJet` stack `ps`. -/
def StackEncl {n : Nat} (c wR : Fin n → ℝ)
    (fs : List ((Fin n → ℝ) → ℝ)) (ps : List (PJet n)) : Prop :=
  fs.length = ps.length ∧
  ∀ (k : Nat) (f : (Fin n → ℝ) → ℝ) (P : PJet n),
    idxGetG fs k = some f → idxGetG ps k = some P → Nonempty (JetEncl96 c wR f P)

private theorem nthOptG_some_of_lt {α : Type} :
    ∀ (l : List α) {m : Nat}, m < l.length → ∃ x, nthOptG l m = some x
  | [], _, hm => absurd hm (Nat.not_lt_zero _)
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: rest, _ + 1, hm => nthOptG_some_of_lt rest (Nat.lt_of_succ_lt_succ hm)

private theorem idxGetG_some_of_lt {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    ∃ x, idxGetG l k = some x :=
  nthOptG_some_of_lt l (by omega)

private theorem idxGetG_cons_lt {α : Type} (a : α) (l : List α) {k : Nat} (hk : k < l.length) :
    idxGetG (a :: l) k = idxGetG l k := by
  unfold idxGetG
  simp only [List.length_cons]
  have hsub : l.length + 1 - 1 - k = (l.length - 1 - k) + 1 := by omega
  rw [hsub]; rfl

private theorem idxGetG_cons_top {α : Type} (a : α) (l : List α) :
    idxGetG (a :: l) l.length = some a := by
  unfold idxGetG
  simp [nthOptG]

private theorem stackEncl_cons {n : Nat} {c wR : Fin n → ℝ}
    {fs : List ((Fin n → ℝ) → ℝ)} {ps : List (PJet n)}
    (hS : StackEncl c wR fs ps) {f : (Fin n → ℝ) → ℝ} {P : PJet n}
    (hE : Nonempty (JetEncl96 c wR f P)) :
    StackEncl c wR (f :: fs) (P :: ps) := by
  refine ⟨by simp [hS.1], fun k f' P' hf' hP' => ?_⟩
  by_cases hlt : k < fs.length
  · have hltP : k < ps.length := by rw [← hS.1]; exact hlt
    rw [idxGetG_cons_lt f fs hlt] at hf'
    rw [idxGetG_cons_lt P ps hltP] at hP'
    exact hS.2 k f' P' hf' hP'
  · by_cases heq : k = fs.length
    · subst heq
      rw [idxGetG_cons_top] at hf'
      rw [hS.1, idxGetG_cons_top] at hP'
      cases hf'; cases hP'; exact hE
    · have hgt : fs.length < k := by omega
      have hgtP : ps.length < k := by rw [← hS.1]; exact hgt
      have h0f : (f :: fs).length - 1 - k = 0 := by simp; omega
      have h0P : (P :: ps).length - 1 - k = 0 := by simp; omega
      unfold idxGetG at hf' hP'
      rw [h0f] at hf'; rw [h0P] at hP'
      simp only [nthOptG] at hf' hP'
      cases hf'; cases hP'; exact hE

theorem pRuleSymK2_sound {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {lit7 : NNode n → Option (PJet n)} {lit7R : Nat → Option ℝ}
    (hLit : Lit7Sound lit7 lit7R)
    {cert : NLICert n} (hc : ∀ i : Fin n, c i = (qrVal (cert.cq i) : ℝ))
    {fs : List ((Fin n → ℝ) → ℝ)} {ps : List (PJet n)}
    (hS : StackEncl c wR fs ps) {nd : NNode n}
    (htag : isOxTag nd.op) (hkids : pKidsOK ps.length nd = true)
    {R : PJet n} (hR : pRuleSymK2 lit7 wp cert ps nd = some R) :
    ∃ f, evalNodeFunI lit7R fs nd = some f ∧ Nonempty (JetEncl96 c wR f R) := by
  unfold pRuleSymK2 at hR
  rcases htag with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h11
  · -- op = 0 (const)
    simp only [h0, pRuleXWith, pRuleWith, Nat.reduceEqDiff, ↓reduceIte, Option.some.injEq] at hR
    subst hR
    exact ⟨fun _ => (qrVal nd.p0 : ℝ), by simp [evalNodeFunI, h0], ⟨jetEncl_dRat nd.p0⟩⟩
  · -- op = 1 (coord)
    simp only [h1, pRuleXWith, pRuleWith, Nat.reduceEqDiff, ↓reduceIte] at hR
    split at hR
    · rename_i ha
      cases hR
      exact ⟨fun x => x ⟨nd.a, ha⟩, by simp [evalNodeFunI, h1, ha],
        ⟨jetEncl_coord (cert.cq ⟨nd.a, ha⟩) ⟨nd.a, ha⟩ (hc ⟨nd.a, ha⟩)⟩⟩
    · cases hR
  · -- op = 2 (add)
    simp only [h2, pRuleXWith, pRuleWith, Nat.reduceEqDiff, ↓reduceIte] at hR
    unfold pKidsOK at hkids; simp only [h2, Bool.and_eq_true, decide_eq_true_eq] at hkids
    obtain ⟨fA, hfA⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.1)
    obtain ⟨fB, hfB⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.2)
    cases hA : idxGetG ps nd.a with
    | none => simp [hA] at hR
    | some A =>
      cases hB : idxGetG ps nd.b with
      | none => simp [hA, hB] at hR
      | some B =>
        simp only [hA, hB, Option.some.injEq] at hR; subst hR
        obtain ⟨hEA⟩ := hS.2 nd.a fA A hfA hA
        obtain ⟨hEB⟩ := hS.2 nd.b fB B hfB hB
        exact ⟨fun x => fA x + fB x, by simp [evalNodeFunI, h2, hfA, hfB],
          ⟨jetEncl_add hEA hEB⟩⟩
  · -- op = 3 (sub)
    simp only [h3, pRuleXWith, pRuleWith, Nat.reduceEqDiff, ↓reduceIte] at hR
    unfold pKidsOK at hkids; simp only [h3, Bool.and_eq_true, decide_eq_true_eq] at hkids
    obtain ⟨fA, hfA⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.1)
    obtain ⟨fB, hfB⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.2)
    cases hA : idxGetG ps nd.a with
    | none => simp [hA] at hR
    | some A =>
      cases hB : idxGetG ps nd.b with
      | none => simp [hA, hB] at hR
      | some B =>
        simp only [hA, hB, Option.some.injEq] at hR; subst hR
        obtain ⟨hEA⟩ := hS.2 nd.a fA A hfA hA
        obtain ⟨hEB⟩ := hS.2 nd.b fB B hfB hB
        exact ⟨fun x => fA x - fB x, by simp [evalNodeFunI, h3, hfA, hfB],
          ⟨jetEncl_sub hEA hEB⟩⟩
  · -- op = 4 (mul)
    simp only [h4, Nat.reduceEqDiff, ↓reduceIte] at hR
    unfold pKidsOK at hkids; simp only [h4, Bool.and_eq_true, decide_eq_true_eq] at hkids
    obtain ⟨fA, hfA⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.1)
    obtain ⟨fB, hfB⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.2)
    cases hA : idxGetG ps nd.a with
    | none => simp [hA] at hR
    | some A =>
      cases hB : idxGetG ps nd.b with
      | none => simp [hA, hB] at hR
      | some B =>
        simp only [hA, hB, Option.some.injEq] at hR; subst hR
        obtain ⟨hEA⟩ := hS.2 nd.a fA A hfA hA
        obtain ⟨hEB⟩ := hS.2 nd.b fB B hfB hB
        refine ⟨fun x => fA x * fB x, by simp [evalNodeFunI, h4, hfA, hfB], ?_⟩
        split_ifs with hCB hCA
        · exact ⟨jetEncl_mulK hEA hEB hCB⟩
        · have h := jetEncl_mulK hEB hEA hCA
          have heq : (fun x => fB x * fA x) = (fun x => fA x * fB x) := by funext x; ring
          rw [heq] at h; exact ⟨h⟩
        · exact ⟨jetEncl_mulS hw0 hwp hEA hEB⟩
  · -- op = 5 (inv)
    simp only [h5, Nat.reduceEqDiff, ↓reduceIte] at hR
    unfold pKidsOK at hkids; simp only [h5, decide_eq_true_eq] at hkids
    obtain ⟨fA, hfA⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids)
    cases hA : idxGetG ps nd.a with
    | none => simp [hA] at hR
    | some A =>
      simp only [hA] at hR
      split_ifs at hR with hok
      · cases hR
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hEA⟩ := hS.2 nd.a fA A hfA hA
        exact ⟨fun x => (fA x)⁻¹, by simp [evalNodeFunI, h5, hfA],
          ⟨jetEncl_inv hw0 hwp hEA hok.1 hok.2⟩⟩
  · -- op = 6 (sqrt)
    simp only [h6, Nat.reduceEqDiff, ↓reduceIte] at hR
    unfold pKidsOK at hkids; simp only [h6, decide_eq_true_eq] at hkids
    obtain ⟨fA, hfA⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids)
    cases hA : idxGetG ps nd.a with
    | none => simp [hA] at hR
    | some A =>
      simp only [hA] at hR
      split_ifs at hR with hok1 hok2
      · cases hR
        simp only [Bool.and_eq_true] at hok1 hok2
        obtain ⟨hEA⟩ := hS.2 nd.a fA A hfA hA
        exact ⟨fun x => Real.sqrt (fA x), by simp [evalNodeFunI, h6, hfA],
          ⟨jetEncl_sqrt hw0 hwp hEA hok1.1 hok1.2 hok2.1.1 hok2.1.2 hok2.2⟩⟩
  · -- op = 7 (lit7)
    simp only [h7, pRuleXWith, pRuleWith, Nat.reduceEqDiff, ↓reduceIte] at hR
    obtain ⟨v, hvR, hv, hg, he⟩ := hLit nd R h7 hR
    exact ⟨fun _ => v, by simp [evalNodeFunI, h7, hvR], ⟨jetEncl_const hv hg he⟩⟩
  · -- op = 11 (atan)
    simp only [h11, ↓reduceIte] at hR
    unfold pKidsOK at hkids; simp only [h11, Bool.and_eq_true, decide_eq_true_eq] at hkids
    obtain ⟨fA, hfA⟩ := idxGetG_some_of_lt fs (by rw [hS.1]; exact hkids.1)
    cases hA : idxGetG ps nd.a with
    | none => simp [hA] at hR
    | some A =>
      simp only [hA] at hR
      split_ifs at hR with hok
      · cases hR
        obtain ⟨hEA⟩ := hS.2 nd.a fA A hfA hA
        exact ⟨fun x => Real.arctan (fA x), by simp [evalNodeFunI, h11, hfA],
          ⟨jetEncl_atan hw0 hwp hEA⟩⟩

theorem pFuseNodesSymK2S_sound {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {lit7 : NNode n → Option (PJet n)} {lit7R : Nat → Option ℝ}
    (hLit : Lit7Sound lit7 lit7R)
    {cert : NLICert n} (hc : ∀ i : Fin n, c i = (qrVal (cert.cq i) : ℝ))
    (nodes : List (NNode n)) (hvoc : ∀ nd ∈ nodes, isOxTag nd.op)
    {fs : List ((Fin n → ℝ) → ℝ)} {ps outP : List (PJet n)}
    (hS : StackEncl c wR fs ps)
    (hfuse : pFuseNodesSymK2S lit7 wp cert nodes ps = some outP) :
    ∃ outF, FoldI (evalNodeFunI lit7R) nodes fs = some outF ∧ StackEncl c wR outF outP := by
  induction nodes generalizing fs ps with
  | nil =>
    simp only [pFuseNodesSymK2S, Option.some.injEq] at hfuse
    subst hfuse
    exact ⟨fs, rfl, hS⟩
  | cons nd rest ih =>
    simp only [pFuseNodesSymK2S] at hfuse
    split_ifs at hfuse with hkids
    · cases hR : pRuleSymK2 lit7 wp cert ps nd with
      | none => simp [hR] at hfuse
      | some R =>
        simp only [hR] at hfuse
        have htag : isOxTag nd.op := hvoc nd (List.mem_cons_self ..)
        obtain ⟨f, hf, hE⟩ := pRuleSymK2_sound hw0 hwp hLit hc hS htag hkids hR
        obtain ⟨outF, hfold, hSout⟩ := ih (fun x hx => hvoc x (List.mem_cons_of_mem _ hx))
          (stackEncl_cons hS hE) hfuse
        exact ⟨outF, by simp [FoldI, hf, hfold], hSout⟩

/-- Master `2^-96` SymK2 positivity theorem for ANY dimension `n : Nat` (zero `TaylorCert`!). -/
theorem pCheckFuseSymK2S_pos_gen {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {lit7 : NNode n → Option (PJet n)} {lit7R : Nat → Option ℝ}
    (hLit : Lit7Sound lit7 lit7R)
    {cert : NLICert n} (hc : ∀ i : Fin n, c i = (qrVal (cert.cq i) : ℝ))
    (hvoc : ∀ nd ∈ cert.nodes, isOxTag nd.op)
    {ff : (Fin n → ℝ) → ℝ} {restF : List ((Fin n → ℝ) → ℝ)}
    (hfold : FoldI (evalNodeFunI lit7R) cert.nodes [] = some (ff :: restF))
    (hchk : pCheckFuseSymK2S lit7 wp cert = true) :
    ∀ x, InBox c wR x → 0 < ff x := by
  unfold pCheckFuseSymK2S at hchk
  cases hfuse : pFuseNodesSymK2S lit7 wp cert cert.nodes [] with
  | none => unfold SymK2.pCheckFuseSymK2S at hchk; rw [hfuse] at hchk; cases hchk
  | some outP =>
    unfold SymK2.pCheckFuseSymK2S at hchk; rw [hfuse] at hchk
    cases outP with
    | nil => cases hchk
    | cons root restP =>
      dsimp only at hchk
      have hS0 : StackEncl c wR [] [] := ⟨rfl, fun k _ _ hf => by simp [idxGetG, nthOptG] at hf⟩
      obtain ⟨outF, hfold', hSout⟩ := pFuseNodesSymK2S_sound hw0 hwp hLit hc cert.nodes hvoc hS0
        hfuse
      rw [hfold] at hfold'
      cases hfold'
      have htopF : idxGetG (ff :: restF) restF.length = some ff := idxGetG_cons_top ff restF
      have hlen : restF.length = restP.length := by
        simpa only [List.length_cons, Nat.succ_inj] using hSout.1
      have htopP : idxGetG (root :: restP) restF.length = some root := by
        rw [hlen]; exact idxGetG_cons_top root restP
      obtain ⟨hEroot⟩ := hSout.2 restF.length ff root htopF htopP
      intro x hx
      exact pSlackOk_pos hw0 hwp hEroot hchk hx

/-- `Lit7Sound` for the 6 Ox constants in any dimension `n` (`pCstN`). -/
def pCstN {n : Nat} (v : PQI) : PJet n :=
  ⟨v, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

theorem lit7Sound_oxLit7P : Lit7Sound oxLit7P oxLit7R := by
  intro nd R _ hR
  unfold oxLit7P at hR
  have h0g : ∀ (v : PQI) (i : Fin 6), pqiMem ((pCst6 v).g i) 0 := fun _ _ => pqiMem_zero
  have h0e : ∀ (v : PQI) (i j : Fin 6), pqiMem ((pCst6 v).eL i j) 0 := fun _ _ _ => by
    unfold PJet.eL pCst6; split_ifs <;> exact pqiMem_zero
  match h : nd.a with
  | 0 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi / 2, rfl, pqiMem_pPi2, h0g _, h0e _⟩
  | 1 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨Real.pi / 4, rfl, pqiMem_pPi4, h0g _, h0e _⟩
  | 2 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨8 * Kepler.Text.mm1, rfl, pqiMem_p8Mm1, h0g _, h0e _⟩
  | 3 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨4 * Kepler.Text.mm1 / Real.pi, rfl, pqiMem_p4Mm1Pi, h0g _,
    h0e _⟩
  | 4 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨gchi0R, rfl, pqiMem_pGchi0, h0g _, h0e _⟩
  | 5 =>
    simp only [h, Option.some.injEq] at hR
    subst hR
    exact ⟨gchi1R, rfl, pqiMem_pGchi1, h0g _, h0e _⟩
  | k + 6 => simp [h] at hR

end Kepler.Nli.Engines.OxCompact.PJet96
