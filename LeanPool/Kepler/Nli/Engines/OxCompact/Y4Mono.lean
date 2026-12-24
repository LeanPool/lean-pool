/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.OxCompact.Y4MonoBase

/-!
# Y4Mono

Kepler.Nli.Engines.OxCompact.Y4Mono — End-to-End `mkOxDerivNodes` Evaluation, Compact/Plain
Tree Soundness, Parameter Dominance (`B`, `cBb`), MVT Pinning, and 7-Orbit Wing-Slab Bridge.

Re-exports `Kepler.Nli.Engines.OxCompact.Y4MonoBase` (V4 symmetry, `HasDerivAt`/`ContinuousOn`,
and compositional prelude/`dxAll`/`derivCoefBlock`/`derivAlgBody` folds).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text
open Y4MonoAux


/-- Root-box checker for derivative / MVT pinning boxes (same as `checkOxRootB` without the
6-dihedral `shift_lo` guard, which is only needed by 6-dih `mkOxNodes` and never by `Y4Mono`). -/
def checkDerivRootB (cfg : OxDebtCfg) (root : CBox6) : Bool :=
  boxValidB root.lo root.hi &&
  ((⟨2463, 999⟩ : OxI.QR).le (root.lo 0)) && ((root.hi 0).le ⟨26508, 9999⟩) &&
  ((List.finRange 6).all fun i =>
    (⟨2, 0⟩ : OxI.QR).le (root.lo i) &&
    (root.hi i).le ⟨28284, 9999⟩ &&
    (if cfg.lmMask i then (root.hi i).le ⟨63, 24⟩ else (⟨63, 24⟩ : OxI.QR).le (root.lo i)))

/-- Root-box invariants needed by `Y4Mono` (`delta >= 50`, `x_i >= 2 > 0`, `lmMask` consistency). -/
structure DerivRootCond (cfg : OxDebtCfg) (root : CBox6) : Prop where
  delta_ge50 : ∀ x, root.mem x → (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
    (x 4 * x 4) (x 5 * x 5)
  coord_pos  : ∀ x, root.mem x → ∀ i : Fin 6, 0 < x i
  coord_ge2  : ∀ x, root.mem x → ∀ i : Fin 6, 2 ≤ x i
  lm_ok      : ∀ x, root.mem x → ∀ i : Fin 6,
    if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i

theorem derivRootCond_of_checkDerivRootB (cfg : OxDebtCfg) (root : CBox6)
    (h : checkDerivRootB cfg root = true) : DerivRootCond cfg root := by
  unfold checkDerivRootB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hval, h0lo⟩, h0hi⟩, hcoords⟩ := h
  have hlo2 : ∀ i : Fin 6, (2 : ℚ) ≤ qrVal (root.lo i) := by
    intro i
    have hi := (hcoords i (List.mem_finRange i)).1.1
    have hq := (qrVal_le _ _).mp hi
    rwa [show qrVal (⟨2, 0⟩ : OxI.QR) = 2 by norm_num [qrVal]] at hq
  have hhiU : ∀ i : Fin 6, qrVal (root.hi i) ≤ (28284 : ℚ) / 10000 := by
    intro i
    have hi := (hcoords i (List.mem_finRange i)).1.2
    have hq := (qrVal_le _ _).mp hi
    rwa [show qrVal (⟨28284, 9999⟩ : OxI.QR) = (28284 : ℚ) / 10000 by norm_num [qrVal]] at hq
  have hdelta : ∀ x, root.mem x → (50 : ℝ) ≤ deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
    (x 4 * x 4) (x 5 * x 5) := by
    intro x hx
    have h0l : (2463 / 1000 : ℝ) ≤ x 0 := by
      have hq := (qrVal_le _ _).mp h0lo
      rw [show qrVal (⟨2463, 999⟩ : OxI.QR) = (2463 : ℚ) / 1000 by norm_num [qrVal]] at hq
      have hq' : (((2463 : ℚ) / 1000 : ℚ) : ℝ) ≤ (qrVal (root.lo 0) : ℝ) := by exact_mod_cast hq
      push_cast at hq'; exact le_trans hq' (hx 0).1
    have h0h : x 0 ≤ (26508 / 10000 : ℝ) := by
      have hq := (qrVal_le _ _).mp h0hi
      rw [show qrVal (⟨26508, 9999⟩ : OxI.QR) = (26508 : ℚ) / 10000 by norm_num [qrVal]] at hq
      have hq' : (qrVal (root.hi 0) : ℝ) ≤ (((26508 : ℚ) / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
      push_cast at hq'; exact le_trans (hx 0).2 hq'
    have hsq_b : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ (8 : ℝ) := by
      intro i
      have hl : (2 : ℝ) ≤ x i := le_trans (by exact_mod_cast hlo2 i) (hx i).1
      have hhi' : (qrVal (root.hi i) : ℝ) ≤ (((28284 : ℚ) / 10000 : ℚ) : ℝ) := by
        exact_mod_cast hhiU i
      push_cast at hhi'
      have hh : x i ≤ (28284 / 10000 : ℝ) := le_trans (hx i).2 hhi'
      exact ⟨by nlinarith, by nlinarith⟩
    exact Kepler.NliBanks5.dX_box_ge_wide _ _ _ _ _ _
      (by nlinarith) (by nlinarith)
      (hsq_b 1).1 (hsq_b 1).2 (hsq_b 2).1 (hsq_b 2).2
      (hsq_b 3).1 (hsq_b 3).2 (hsq_b 4).1 (hsq_b 4).2
      (hsq_b 5).1 (hsq_b 5).2
  refine ⟨hdelta, ?_, ?_, ?_⟩
  · intro x hx i
    have hl : (2 : ℝ) ≤ x i := le_trans (by exact_mod_cast hlo2 i) (hx i).1
    linarith
  · intro x hx i
    exact le_trans (by exact_mod_cast hlo2 i) (hx i).1
  · intro x hx i
    have hlm := (hcoords i (List.mem_finRange i)).2
    have h2h0 : (2 * h0 : ℝ) = (qrVal (⟨63, 24⟩ : OxI.QR) : ℝ) := by
      rw [show qrVal (⟨63, 24⟩ : OxI.QR) = (63 : ℚ) / 25 by norm_num [qrVal]]
      unfold h0; norm_num
    rw [h2h0]
    by_cases hm : cfg.lmMask i = true
    · simp only [hm, ite_true] at hlm ⊢
      exact le_trans (hx i).2 (by exact_mod_cast (qrVal_le _ _).mp hlm)
    · simp only [hm, Bool.false_eq_true, ite_false] at hlm ⊢
      exact le_trans (by exact_mod_cast (qrVal_le _ _).mp hlm) (hx i).1

/-- Extra side-condition for `d2` evaluation (`0 < dXPartY 4 x`, so `den + dX_4 > 0` and `shift_lo`
holds). -/
def DerivD2Cond (mode : OxDerivMode) (root : CBox6) : Prop :=
  mode = .d2 → ∀ x, root.mem x → 0 < dXPartY 4 x

private def DerivPrefixFold (cfg : OxDebtCfg) (ns : Bool) (s0 s1 s2 s3 : OxI.QR)
    (accP : List ((Fin 6 → ℝ) → ℝ)) (c0 c1 c2 c3 c4 c5 : Nat) : Prop :=
  let pre := derivPreludeNodes ns s0 s1 s2 s3 ++ dxAllNodes
  let cNegG : OxI.QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let head : List (OxI.NNode 6) := [mkc cNegG, mkc cfg.cB]
  let b0 := 105
  let k0 := derivCoefBlock (cfg.lmMask 0) true  0 103 104 b0
  let b1 := b0 + k0.length
  let k1 := derivCoefBlock (cfg.lmMask 1) false 1 103 104 b1
  let b2 := b1 + k1.length
  let k2 := derivCoefBlock (cfg.lmMask 2) false 2 103 104 b2
  let b3 := b2 + k2.length
  let k3 := derivCoefBlock (cfg.lmMask 3) false 3 103 104 b3
  let b4 := b3 + k3.length
  let k4 := derivCoefBlock (cfg.lmMask 4) false 4 103 104 b4
  let b5 := b4 + k4.length
  let k5 := derivCoefBlock (cfg.lmMask 5) false 5 103 104 b5
  FoldI evalOxFun6I (pre ++ head ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5) [] = some accP ∧
  b0 + k0.length - 1 = c0 ∧ b1 + k1.length - 1 = c1 ∧ b2 + k2.length - 1 = c2 ∧
  b3 + k3.length - 1 = c3 ∧ b4 + k4.length - 1 = c4 ∧ b5 + k5.length - 1 = c5 ∧
  b5 + k5.length = accP.length

private structure DerivPrefixWitness (cfg : OxDebtCfg) (ns : Bool) (s0 s1 s2 s3 : OxI.QR) where
  acc : List ((Fin 6 → ℝ) → ℝ)
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  invariant : DxAllInv ns acc
  coef0 : c0 < acc.length ∧ OxI.idxGetG acc c0 = some (oxDerivCoef cfg 0)
  coef1 : c1 < acc.length ∧ OxI.idxGetG acc c1 = some (oxDerivCoef cfg 1)
  coef2 : c2 < acc.length ∧ OxI.idxGetG acc c2 = some (oxDerivCoef cfg 2)
  coef3 : c3 < acc.length ∧ OxI.idxGetG acc c3 = some (oxDerivCoef cfg 3)
  coef4 : c4 < acc.length ∧ OxI.idxGetG acc c4 = some (oxDerivCoef cfg 4)
  coef5 : c5 < acc.length ∧ OxI.idxGetG acc c5 = some (oxDerivCoef cfg 5)
  fold : DerivPrefixFold cfg ns s0 s1 s2 s3 acc c0 c1 c2 c3 c4 c5

private theorem fold_derivPrefix (cfg : OxDebtCfg) (ns : Bool) (s0 s1 s2 s3 : OxI.QR) :
    Nonempty (DerivPrefixWitness cfg ns s0 s1 s2 s3) := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_derivPrelude ns s0 s1 s2 s3
  obtain ⟨acc1, hf1, hl1, hdx1⟩ := fold_dxAll hp0 hl0
  -- Fold head = [mkc cNegG, mkc cfg.cB]
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hnegG_q : (qrVal (if cfg.gHalf then (⟨-1, 1⟩ : OxI.QR) else ⟨-1, 0⟩) : ℝ) = -gR := by
    cases hg : cfg.gHalf <;>
      (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; norm_num [qrVal])
  let fNegG : (Fin 6 → ℝ) → ℝ := fun _ => -gR
  let fB : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cB : ℝ)
  have hfHead : FoldI evalOxFun6I [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] acc1 =
      some ([fB, fNegG] ++ acc1) := by
    have s0' : evalOxFun6I acc1 (mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩)) = some fNegG := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]; rw [hnegG_q]; rfl
    have s1' : evalOxFun6I (fNegG :: acc1) (mkc cfg.cB) = some fB := rfl
    exact fold_cons_eq s0' (fold_cons_eq s1' rfl)
  set accH := [fB, fNegG] ++ acc1
  have hlH : accH.length = 105 := by simp [accH, hl1]
  have hdxH : DxAllInv ns accH := hdx1.append [fB, fNegG]
  have hngH : OxI.idxGetG accH 103 = some fNegG := by
    rw [show accH = [fB, fNegG] ++ acc1 from rfl, show 103 = acc1.length + 0 by omega,
        idxGetI_of_prefix _ acc1 0 (by simp)]; rfl
  have hbH : OxI.idxGetG accH 104 = some fB := by
    rw [show accH = [fB, fNegG] ++ acc1 from rfl, show 104 = acc1.length + 1 by omega,
        idxGetI_of_prefix _ acc1 1 (by simp)]; rfl
  -- Fold the 6 coefficient blocks k0..k5
  obtain ⟨cm0, hfk0, hlk0, hgk0⟩ := fold_derivCoefBlock hdxH.pre cfg 0 103 104 (by omega) (by omega)
    hngH hbH
  set accK0 := cm0 ++ accH
  have hlK0 : 105 ≤ accK0.length := by
    rw [show accK0 = cm0 ++ accH from rfl, List.length_append]
    omega
  have hdxK0 := hdxH.append cm0
  have hngK0 : OxI.idxGetG accK0 103 = some fNegG := by
    rw [idxGetI_append cm0 accH 103 (by omega)]
    exact hngH
  have hbK0 : OxI.idxGetG accK0 104 = some fB := by
    rw [idxGetI_append cm0 accH 104 (by omega)]
    exact hbH
  obtain ⟨cm1, hfk1, hlk1, hgk1⟩ := fold_derivCoefBlock hdxK0.pre cfg 1 103 104
    (by change 103 < accK0.length; omega) (by change 104 < accK0.length; omega) hngK0 hbK0
  set accK1 := cm1 ++ accK0
  have hlK1 : 105 ≤ accK1.length := by
    rw [show accK1 = cm1 ++ accK0 from rfl, List.length_append]
    omega
  have hdxK1 := hdxK0.append cm1
  have hngK1 : OxI.idxGetG accK1 103 = some fNegG := by
    rw [idxGetI_append cm1 accK0 103 (by omega)]
    exact hngK0
  have hbK1 : OxI.idxGetG accK1 104 = some fB := by
    rw [idxGetI_append cm1 accK0 104 (by omega)]
    exact hbK0
  obtain ⟨cm2, hfk2, hlk2, hgk2⟩ := fold_derivCoefBlock hdxK1.pre cfg 2 103 104
    (by change 103 < accK1.length; omega) (by change 104 < accK1.length; omega) hngK1 hbK1
  set accK2 := cm2 ++ accK1
  have hlK2 : 105 ≤ accK2.length := by
    rw [show accK2 = cm2 ++ accK1 from rfl, List.length_append]
    omega
  have hdxK2 := hdxK1.append cm2
  have hngK2 : OxI.idxGetG accK2 103 = some fNegG := by
    rw [idxGetI_append cm2 accK1 103 (by omega)]
    exact hngK1
  have hbK2 : OxI.idxGetG accK2 104 = some fB := by
    rw [idxGetI_append cm2 accK1 104 (by omega)]
    exact hbK1
  obtain ⟨cm3, hfk3, hlk3, hgk3⟩ := fold_derivCoefBlock hdxK2.pre cfg 3 103 104
    (by change 103 < accK2.length; omega) (by change 104 < accK2.length; omega) hngK2 hbK2
  set accK3 := cm3 ++ accK2
  have hlK3 : 105 ≤ accK3.length := by
    rw [show accK3 = cm3 ++ accK2 from rfl, List.length_append]
    omega
  have hdxK3 := hdxK2.append cm3
  have hngK3 : OxI.idxGetG accK3 103 = some fNegG := by
    rw [idxGetI_append cm3 accK2 103 (by omega)]
    exact hngK2
  have hbK3 : OxI.idxGetG accK3 104 = some fB := by
    rw [idxGetI_append cm3 accK2 104 (by omega)]
    exact hbK2
  obtain ⟨cm4, hfk4, hlk4, hgk4⟩ := fold_derivCoefBlock hdxK3.pre cfg 4 103 104
    (by change 103 < accK3.length; omega) (by change 104 < accK3.length; omega) hngK3 hbK3
  set accK4 := cm4 ++ accK3
  have hlK4 : 105 ≤ accK4.length := by
    rw [show accK4 = cm4 ++ accK3 from rfl, List.length_append]
    omega
  have hdxK4 := hdxK3.append cm4
  have hngK4 : OxI.idxGetG accK4 103 = some fNegG := by
    rw [idxGetI_append cm4 accK3 103 (by omega)]
    exact hngK3
  have hbK4 : OxI.idxGetG accK4 104 = some fB := by
    rw [idxGetI_append cm4 accK3 104 (by omega)]
    exact hbK3
  obtain ⟨cm5, hfk5, hlk5, hgk5⟩ := fold_derivCoefBlock hdxK4.pre cfg 5 103 104
    (by change 103 < accK4.length; omega) (by change 104 < accK4.length; omega) hngK4 hbK4
  set accP := cm5 ++ accK4
  have hdxP := hdxK4.append cm5
  -- Track exact indices c0..c5 and bAlg = accP.length
  have hcm_pos : ∀ (il iz : Bool) (k n b base : Nat), 1 ≤ (derivCoefBlock il iz k n b base).length
    := by
    intro il iz k n b base; unfold derivCoefBlock; cases il <;> cases iz <;> simp
  have hl0_pos : 1 ≤ cm0.length := by rw [hlk0]; exact hcm_pos _ _ _ _ _ _
  have hl1_pos : 1 ≤ cm1.length := by rw [hlk1]; exact hcm_pos _ _ _ _ _ _
  have hl2_pos : 1 ≤ cm2.length := by rw [hlk2]; exact hcm_pos _ _ _ _ _ _
  have hl3_pos : 1 ≤ cm3.length := by rw [hlk3]; exact hcm_pos _ _ _ _ _ _
  have hl4_pos : 1 ≤ cm4.length := by rw [hlk4]; exact hcm_pos _ _ _ _ _ _
  have hl5_pos : 1 ≤ cm5.length := by rw [hlk5]; exact hcm_pos _ _ _ _ _ _
  set c0 := accH.length + cm0.length - 1
  set c1 := accK0.length + cm1.length - 1
  set c2 := accK1.length + cm2.length - 1
  set c3 := accK2.length + cm3.length - 1
  set c4 := accK3.length + cm4.length - 1
  set c5 := accK4.length + cm5.length - 1
  have hc0 : c0 < accP.length ∧ OxI.idxGetG accP c0 = some (oxDerivCoef cfg 0) := by
    have hlt0 : c0 < accK0.length := by simp [accK0, c0]; omega
    refine ⟨by simp [accP, accK4, accK3, accK2, accK1]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1) ++ accK0 by simp [accP, accK4, accK3, accK2,
      accK1, List.append_assoc],
        idxGetI_append _ accK0 c0 hlt0]; exact hgk0
  have hc1 : c1 < accP.length ∧ OxI.idxGetG accP c1 = some (oxDerivCoef cfg 1) := by
    have hlt1 : c1 < accK1.length := by simp [accK1, c1]; omega
    refine ⟨by simp [accP, accK4, accK3, accK2]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4 ++ cm3 ++ cm2) ++ accK1 by simp [accP, accK4, accK3, accK2,
      List.append_assoc],
        idxGetI_append _ accK1 c1 hlt1]; exact hgk1
  have hc2 : c2 < accP.length ∧ OxI.idxGetG accP c2 = some (oxDerivCoef cfg 2) := by
    have hlt2 : c2 < accK2.length := by simp [accK2, c2]; omega
    refine ⟨by simp [accP, accK4, accK3]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4 ++ cm3) ++ accK2 by simp [accP, accK4, accK3, List.append_assoc],
        idxGetI_append _ accK2 c2 hlt2]; exact hgk2
  have hc3 : c3 < accP.length ∧ OxI.idxGetG accP c3 = some (oxDerivCoef cfg 3) := by
    have hlt3 : c3 < accK3.length := by simp [accK3, c3]; omega
    refine ⟨by simp [accP, accK4]; omega, ?_⟩
    rw [show accP = (cm5 ++ cm4) ++ accK3 by simp [accP, accK4, List.append_assoc],
        idxGetI_append _ accK3 c3 hlt3]; exact hgk3
  have hc4 : c4 < accP.length ∧ OxI.idxGetG accP c4 = some (oxDerivCoef cfg 4) := by
    have hlt4 : c4 < accK4.length := by simp [accK4, c4]; omega
    refine ⟨by simp [accP]; omega, ?_⟩
    rw [idxGetI_append cm5 accK4 c4 hlt4]; exact hgk4
  have hc5 : c5 < accP.length ∧ OxI.idxGetG accP c5 = some (oxDerivCoef cfg 5) :=
    ⟨by simp [accP, c5]; omega, hgk5⟩
  have hPrefixFold : DerivPrefixFold cfg ns s0 s1 s2 s3 accP c0 c1 c2 c3 c4 c5 := by
    unfold DerivPrefixFold
    have eb0 : accH.length = 105 := hlH
    have hlk0' : cm0.length = (derivCoefBlock (cfg.lmMask 0) true 0 103 104 105).length := by
      rw [← eb0]; exact hlk0
    have eb1 : accK0.length = 105 + (derivCoefBlock (cfg.lmMask 0) true 0 103 104 105).length := by
      simp only [accK0, List.length_append, hlk0', eb0]; omega
    have hlk1' : cm1.length = (derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length).length :=
      hlk1
    have eb2 : accK1.length = accK0.length + (derivCoefBlock (cfg.lmMask 1) false 1 103 104
      accK0.length).length := by
      simp only [accK1, List.length_append, hlk1']; omega
    have hlk2' : cm2.length = (derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length).length :=
      hlk2
    have eb3 : accK2.length = accK1.length + (derivCoefBlock (cfg.lmMask 2) false 2 103 104
      accK1.length).length := by
      simp only [accK2, List.length_append, hlk2']; omega
    have hlk3' : cm3.length = (derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length).length :=
      hlk3
    have eb4 : accK3.length = accK2.length + (derivCoefBlock (cfg.lmMask 3) false 3 103 104
      accK2.length).length := by
      simp only [accK3, List.length_append, hlk3']; omega
    have hlk4' : cm4.length = (derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length).length :=
      hlk4
    have eb5 : accK4.length = accK3.length + (derivCoefBlock (cfg.lmMask 4) false 4 103 104
      accK3.length).length := by
      simp only [accK4, List.length_append, hlk4']; omega
    have hlk5' : cm5.length = (derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length).length :=
      hlk5
    have eb6 : accP.length = accK4.length + (derivCoefBlock (cfg.lmMask 5) false 5 103 104
      accK4.length).length := by
      simp only [accP, List.length_append, hlk5']; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fold_append_chain (a1 := accK4)
        (fold_append_chain (a1 := accK3)
          (fold_append_chain (a1 := accK2)
            (fold_append_chain (a1 := accK1)
              (fold_append_chain (a1 := accK0)
                (fold_append_chain (a1 := accH)
                  (fold_append_chain (fold_append_chain hf0 hf1) hfHead)
                  (by rw [← eb0]; exact hfk0))
                (by rw [← eb1]; exact hfk1))
              (by rw [← eb1, ← eb2]; exact hfk2))
            (by rw [← eb1, ← eb2, ← eb3]; exact hfk3))
          (by rw [← eb1, ← eb2, ← eb3, ← eb4]; exact hfk4))
        (by rw [← eb1, ← eb2, ← eb3, ← eb4, ← eb5]; exact hfk5)
    · dsimp only [c0]; rw [eb0, hlk0']
    · dsimp only [c1]; rw [← eb1, hlk1']
    · dsimp only [c2]; rw [← eb1, ← eb2, hlk2']
    · dsimp only [c3]; rw [← eb1, ← eb2, ← eb3, hlk3']
    · dsimp only [c4]; rw [← eb1, ← eb2, ← eb3, ← eb4, hlk4']
    · dsimp only [c5]; rw [← eb1, ← eb2, ← eb3, ← eb4, ← eb5, hlk5']
    · rw [← eb1, ← eb2, ← eb3, ← eb4, ← eb5, ← eb6]
  exact ⟨⟨accP, c0, c1, c2, c3, c4, c5, hdxP, hc0, hc1, hc2, hc3, hc4, hc5, hPrefixFold⟩⟩

private theorem evalDerivNodesD4Alg {cfg : OxDebtCfg} {root : CBox6}
    (s0 s1 s2 s3 : OxI.QR) (witness : DerivPrefixWitness cfg false s0 s1 s2 s3) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxDerivNodes .d4Alg cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, root.mem x → f x = oxDerivTarget .d4Alg cfg x) := by
  obtain ⟨accP, c0, c1, c2, c3, c4, c5, hdxP, hc0, hc1, hc2, hc3, hc4, hc5, hPrefixFold⟩ := witness
  unfold DerivPrefixFold at hPrefixFold
  obtain ⟨hfPre, ec0, ec1, ec2, ec3, ec4, ec5, ebAlg⟩ := hPrefixFold
  have hlenP := hdxP.hlen
  have hdxP1 : 66 < accP.length ∧ OxI.idxGetG accP 66 = some (dXPartY 1) :=
    ⟨by omega, hdxP.hdx1⟩
  have hdxP2 : 75 < accP.length ∧ OxI.idxGetG accP 75 = some (dXPartY 2) :=
    ⟨by omega, hdxP.hdx2⟩
  have hdxP3 : 84 < accP.length ∧ OxI.idxGetG accP 84 = some (dXPartY 3) :=
    ⟨by omega, hdxP.hdx3⟩
  have hdxP4 : 93 < accP.length ∧ OxI.idxGetG accP 93 = some (dXPartY 4) :=
    ⟨by omega, hdxP.hdx4⟩
  have hdxP5 : 102 < accP.length ∧ OxI.idxGetG accP 102 = some (dXPartY 5) :=
    ⟨by omega, hdxP.hdx5⟩
  obtain ⟨mAlg, hfAlg, _⟩ := fold_derivAlgBody hdxP.pre cfg 3 0 1 2 4 5
    84 102 93 75 66 c0 c1 c2 c4 c5 c3 _ _ _ _ _ _ _ _ _ _ _
    hdxP3 hdxP5 hdxP4 hdxP2 hdxP1 hc0 hc1 hc2 hc4 hc5 hc3
  refine ⟨oxDerivAlg4 cfg, mAlg ++ accP, ?_, fun _ _ => rfl⟩
  unfold mkOxDerivNodes
  dsimp only
  rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
  exact fold_append_chain hfPre hfAlg

private theorem evalDerivNodesD4Full {cfg : OxDebtCfg} {root : CBox6}
    (s0 s1 s2 s3 : OxI.QR) (witness : DerivPrefixWitness cfg true s0 s1 s2 s3) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxDerivNodes .d4Full cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, root.mem x → f x = oxDerivTarget .d4Full cfg x) := by
  obtain ⟨accP, c0, c1, c2, c3, c4, c5, hdxP, hc0, hc1, hc2, hc3, hc4, hc5, hPrefixFold⟩ := witness
  unfold DerivPrefixFold at hPrefixFold
  obtain ⟨hfPre, ec0, ec1, ec2, ec3, ec4, ec5, ebAlg⟩ := hPrefixFold
  have hlenP := hdxP.hlen
  have hdxP1 : 66 < accP.length ∧ OxI.idxGetG accP 66 = some (dXPartY 1) :=
    ⟨by omega, hdxP.hdx1⟩
  have hdxP2 : 75 < accP.length ∧ OxI.idxGetG accP 75 = some (dXPartY 2) :=
    ⟨by omega, hdxP.hdx2⟩
  have hdxP3 : 84 < accP.length ∧ OxI.idxGetG accP 84 = some (dXPartY 3) :=
    ⟨by omega, hdxP.hdx3⟩
  have hdxP4 : 93 < accP.length ∧ OxI.idxGetG accP 93 = some (dXPartY 4) :=
    ⟨by omega, hdxP.hdx4⟩
  have hdxP5 : 102 < accP.length ∧ OxI.idxGetG accP 102 = some (dXPartY 5) :=
    ⟨by omega, hdxP.hdx5⟩
  obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody hdxP.pre cfg 3 0 1 2 4 5
    84 102 93 75 66 c0 c1 c2 c4 c5 c3 _ _ _ _ _ _ _ _ _ _ _
    hdxP3 hdxP5 hdxP4 hdxP2 hdxP1 hc0 hc1 hc2 hc4 hc5 hc3
  set accA := oxDerivAlg4 cfg :: mAlg ++ accP
  have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg4 cfg :: mAlg)
  have hlA : accA.length = accP.length + 57 := by
    simp only [List.length_cons] at hlAlg; simp [accA]; omega
  have hidxAlg : OxI.idxGetG accA (accP.length + 56) = some (oxDerivAlg4 cfg) := by
    have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
    rw [h]; exact idxGetI_cons_top _ _
  cases hbm : cfg.hasBump
  · refine ⟨oxDerivAlg4 cfg, mAlg ++ accP, ?_, fun x _ => by unfold oxDerivTarget; simp [hbm]⟩
    unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_false, ite_true, List.append_nil]
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    exact fold_append_chain hfPre hfAlg
  · have hqHalf : (qrVal (⟨1, 1⟩ : OxI.QR) : ℝ) = 1 / 2 := by norm_num [qrVal]
    have hqH0 : (qrVal (⟨63, 49⟩ : OxI.QR) : ℝ) = 63 / 50 := by norm_num [qrVal]
    have hqKB : (qrVal (⟨125000, 106928⟩ : OxI.QR) : ℝ) = 125000 / 106929 := by norm_num [qrVal]
    set t := accA.length
    let q0 : (Fin 6 → ℝ) → ℝ := fun _ => 1 / 2
    let q1 : (Fin 6 → ℝ) → ℝ := fun _ => 63 / 50
    let q2 : (Fin 6 → ℝ) → ℝ := fun _ => 125000 / 106929
    let q3 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * (1 / 2)
    let q4 : (Fin 6 → ℝ) → ℝ := fun x => q3 x - 63 / 50
    let q5 : (Fin 6 → ℝ) → ℝ := fun x => q4 x * (125000 / 106929)
    let q6 : (Fin 6 → ℝ) → ℝ := fun x => q5 x * Real.sqrt (deltaXY x)
    let q7 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg4 cfg x + q6 x
    have s0' : evalOxFun6I accA (mkc ⟨1, 1⟩) = some q0 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]
      rw [hqHalf]
      rfl
    have s1' : evalOxFun6I ([q0] ++ accA) (mkc ⟨63, 49⟩) = some q1 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]
      rw [hqH0]
      rfl
    have s2' : evalOxFun6I ([q1, q0] ++ accA) (mkc ⟨125000, 106928⟩) = some q2 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]
      rw [hqKB]
      rfl
    have s3' : evalOxFun6I ([q2, q1, q0] ++ accA) (mk2 4 3 t) = some q3 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_append _ accA 3 (by have := hdxA.hlen; omega),
          show OxI.idxGetG accA 3 = some (fun x => x 3) from hdxA.pre.hy 3,
          show t = accA.length + 0 from rfl, idxGetI_of_prefix _ accA 0 (by simp)]; rfl
    have s4' : evalOxFun6I ([q3, q2, q1, q0] ++ accA) (mk2 3 (t + 3) (t + 1)) = some q4 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ accA 3 (by simp), idxGetI_of_prefix _ accA 1 (by simp)]; rfl
    have s5' : evalOxFun6I ([q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 4) (t + 2)) = some q5 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ accA 4 (by simp), idxGetI_of_prefix _ accA 2 (by simp)]; rfl
    have s6' : evalOxFun6I ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 5) 38) = some q6 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ accA 5 (by simp),
        idxGetI_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
    have s7' : evalOxFun6I ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 (accP.length + 56) (t +
      6)) = some q7 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetI_of_prefix _ accA 6
        (by simp)]; rfl
    have htail : FoldI evalOxFun6I [mkc ⟨1, 1⟩, mkc ⟨63, 49⟩, mkc ⟨125000, 106928⟩,
        mk2 4 3 t, mk2 3 (t+3) (t+1), mk2 4 (t+4) (t+2), mk2 4 (t+5) 38, mk2 2 (accP.length + 56)
          (t+6)] accA =
        some (q7 :: [q6, q5, q4, q3, q2, q1, q0] ++ accA) :=
      fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
        (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7' rfl)))))))
    refine ⟨q7, [q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, fun x _ => by unfold oxDerivTarget; simp
      [hbm, q7, q6, q5, q4, q3]⟩
    unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_true]
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    have hlenAlg : (derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3
      accP.length).length = 57 := by
      unfold derivAlgBody heronUpsNodes; simp
    rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
    exact fold_append_chain (fold_append_chain hfPre hfAlg) htail

private theorem evalDerivNodesD1 {cfg : OxDebtCfg} {root : CBox6}
    (s0 s1 s2 s3 : OxI.QR) (witness : DerivPrefixWitness cfg true s0 s1 s2 s3) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxDerivNodes .d1 cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, root.mem x → f x = oxDerivTarget .d1 cfg x) := by
  obtain ⟨accP, c0, c1, c2, c3, c4, c5, hdxP, hc0, hc1, hc2, hc3, hc4, hc5, hPrefixFold⟩ := witness
  unfold DerivPrefixFold at hPrefixFold
  obtain ⟨hfPre, ec0, ec1, ec2, ec3, ec4, ec5, ebAlg⟩ := hPrefixFold
  have hlenP := hdxP.hlen
  have hdxP0 : 57 < accP.length ∧ OxI.idxGetG accP 57 = some (dXPartY 0) :=
    ⟨by omega, hdxP.hdx0⟩
  have hdxP1 : 66 < accP.length ∧ OxI.idxGetG accP 66 = some (dXPartY 1) :=
    ⟨by omega, hdxP.hdx1⟩
  have hdxP2 : 75 < accP.length ∧ OxI.idxGetG accP 75 = some (dXPartY 2) :=
    ⟨by omega, hdxP.hdx2⟩
  have hdxP4 : 93 < accP.length ∧ OxI.idxGetG accP 93 = some (dXPartY 4) :=
    ⟨by omega, hdxP.hdx4⟩
  have hdxP5 : 102 < accP.length ∧ OxI.idxGetG accP 102 = some (dXPartY 5) :=
    ⟨by omega, hdxP.hdx5⟩
  obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody hdxP.pre cfg 0 3 1 5 2 4
    57 75 93 66 102 c3 c1 c5 c2 c4 c0 _ _ _ _ _ _ _ _ _ _ _
    hdxP0 hdxP2 hdxP4 hdxP1 hdxP5 hc3 hc1 hc5 hc2 hc4 hc0
  set accA := oxDerivAlg1 cfg :: mAlg ++ accP
  have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg1 cfg :: mAlg)
  have hlA : accA.length = accP.length + 57 := by
    simp only [List.length_cons] at hlAlg; simp [accA]; omega
  have hidxAlg : OxI.idxGetG accA (accP.length + 56) = some (oxDerivAlg1 cfg) := by
    have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
    rw [h]; exact idxGetI_cons_top _ _
  set t := accA.length
  cases hbm : cfg.hasBump
  · let q0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cA : ℝ)
    let q1 : (Fin 6 → ℝ) → ℝ := fun x => q0 x * Real.sqrt (deltaXY x)
    let q2 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg1 cfg x + q1 x
    have s0' : evalOxFun6I accA (mkc cfg.cA) = some q0 := rfl
    have s1' : evalOxFun6I ([q0] ++ accA) (mk2 4 t 38) = some q1 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [show t = accA.length + 0 from rfl, idxGetI_of_prefix _ accA 0 (by simp),
          idxGetI_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
    have s2' : evalOxFun6I ([q1, q0] ++ accA) (mk2 2 (accP.length + 56) (t + 1)) = some q2 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetI_of_prefix _ accA 1
        (by simp)]; rfl
    refine ⟨q2, [q1, q0] ++ accA, ?_, fun x _ => by unfold oxDerivTarget; simp [hbm, q2, q1, q0]⟩
    unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_false, ite_true]
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    have hlenAlg : (derivAlgBody cfg 0 3 57 1 5 75 93 2 4 66 102 c3 c1 c5 c2 c4 c0
      accP.length).length = 57 := by
      unfold derivAlgBody heronUpsNodes; simp
    rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
    exact fold_append_chain (fold_append_chain hfPre hfAlg) (fold_cons_eq s0' (fold_cons_eq s1'
      (fold_cons_eq s2' rfl)))
  · have hqHalf : (qrVal (⟨1, 1⟩ : OxI.QR) : ℝ) = 1 / 2 := by norm_num [qrVal]
    have hqH0 : (qrVal (⟨63, 49⟩ : OxI.QR) : ℝ) = 63 / 50 := by norm_num [qrVal]
    have hqKB : (qrVal (⟨125000, 106928⟩ : OxI.QR) : ℝ) = 125000 / 106929 := by norm_num [qrVal]
    let q0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cA : ℝ)
    let q1 : (Fin 6 → ℝ) → ℝ := fun _ => 1 / 2
    let q2 : (Fin 6 → ℝ) → ℝ := fun _ => 63 / 50
    let q3 : (Fin 6 → ℝ) → ℝ := fun _ => 125000 / 106929
    let q4 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * (1 / 2)
    let q5 : (Fin 6 → ℝ) → ℝ := fun x => q4 x - 63 / 50
    let q6 : (Fin 6 → ℝ) → ℝ := fun x => q5 x * (125000 / 106929)
    let q7 : (Fin 6 → ℝ) → ℝ := fun x => q0 x - q6 x
    let q8 : (Fin 6 → ℝ) → ℝ := fun x => q7 x * Real.sqrt (deltaXY x)
    let q9 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg1 cfg x + q8 x
    have s0' : evalOxFun6I accA (mkc cfg.cA) = some q0 := rfl
    have s1' : evalOxFun6I ([q0] ++ accA) (mkc ⟨1, 1⟩) = some q1 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]
      rw [hqHalf]
      rfl
    have s2' : evalOxFun6I ([q1, q0] ++ accA) (mkc ⟨63, 49⟩) = some q2 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]
      rw [hqH0]
      rfl
    have s3' : evalOxFun6I ([q2, q1, q0] ++ accA) (mkc ⟨125000, 106928⟩) = some q3 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]
      rw [hqKB]
      rfl
    have s4' : evalOxFun6I ([q3, q2, q1, q0] ++ accA) (mk2 4 0 (t + 1)) = some q4 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_append _ accA 0 (by have := hdxA.hlen; omega),
          show OxI.idxGetG accA 0 = some (fun x => x 0) from hdxA.pre.hy 0,
          idxGetI_of_prefix _ accA 1 (by simp)]; rfl
    have s5' : evalOxFun6I ([q4, q3, q2, q1, q0] ++ accA) (mk2 3 (t + 4) (t + 2)) = some q5 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ accA 4 (by simp), idxGetI_of_prefix _ accA 2 (by simp)]; rfl
    have s6' : evalOxFun6I ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 5) (t + 3)) = some q6 :=
      by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ accA 5 (by simp), idxGetI_of_prefix _ accA 3 (by simp)]; rfl
    have s7' : evalOxFun6I ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 t (t + 6)) = some q7 :=
      by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [show t = accA.length + 0 from rfl, idxGetI_of_prefix _ accA 0 (by simp),
        idxGetI_of_prefix _ accA 6 (by simp)]; rfl
    have s8' : evalOxFun6I ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 7) 38) = some q8
      := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_of_prefix _ accA 7 (by simp),
        idxGetI_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
    have s9' : evalOxFun6I ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 (accP.length +
      56) (t + 8)) = some q9 := by
      dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetI_of_prefix _ accA 8
        (by simp)]; rfl
    refine ⟨q9, [q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, fun x _ => ?_⟩
    swap
    · unfold oxDerivTarget
      simp [hbm, q9, q8, q7, q6, q5, q4, q0]
    unfold mkOxDerivNodes; dsimp only; simp only [hbm, Bool.not_true]
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    have hlenAlg : (derivAlgBody cfg 0 3 57 1 5 75 93 2 4 66 102 c3 c1 c5 c2 c4 c0
      accP.length).length = 57 := by
      unfold derivAlgBody heronUpsNodes; simp
    rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
    exact fold_append_chain (fold_append_chain hfPre hfAlg)
      (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
        (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7' (fold_cons_eq s8'
          (fold_cons_eq s9' rfl))))))))))

private theorem evalDerivNodesD2 {cfg : OxDebtCfg} {root : CBox6}
    (hroot : DerivRootCond cfg root) (hd2 : DerivD2Cond .d2 root)
    (s0 s1 s2 s3 : OxI.QR) (witness : DerivPrefixWitness cfg true s0 s1 s2 s3) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxDerivNodes .d2 cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, root.mem x → f x = oxDerivTarget .d2 cfg x) := by
  obtain ⟨accP, c0, c1, c2, c3, c4, c5, hdxP, hc0, hc1, hc2, hc3, hc4, hc5, hPrefixFold⟩ := witness
  unfold DerivPrefixFold at hPrefixFold
  obtain ⟨hfPre, ec0, ec1, ec2, ec3, ec4, ec5, ebAlg⟩ := hPrefixFold
  have hlenP := hdxP.hlen
  have hdxP0 : 57 < accP.length ∧ OxI.idxGetG accP 57 = some (dXPartY 0) :=
    ⟨by omega, hdxP.hdx0⟩
  have hdxP1 : 66 < accP.length ∧ OxI.idxGetG accP 66 = some (dXPartY 1) :=
    ⟨by omega, hdxP.hdx1⟩
  have hdxP2 : 75 < accP.length ∧ OxI.idxGetG accP 75 = some (dXPartY 2) :=
    ⟨by omega, hdxP.hdx2⟩
  have hdxP3 : 84 < accP.length ∧ OxI.idxGetG accP 84 = some (dXPartY 3) :=
    ⟨by omega, hdxP.hdx3⟩
  have hdxP5 : 102 < accP.length ∧ OxI.idxGetG accP 102 = some (dXPartY 5) :=
    ⟨by omega, hdxP.hdx5⟩
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  obtain ⟨mAlg, hfAlg, hlAlg⟩ := fold_derivAlgBody hdxP.pre cfg 1 4 0 5 2 3
    66 75 84 57 102 c4 c0 c5 c2 c3 c1 _ _ _ _ _ _ _ _ _ _ _
    hdxP1 hdxP2 hdxP3 hdxP0 hdxP5 hc4 hc0 hc5 hc2 hc3 hc1
  set accA := oxDerivAlg2 cfg :: mAlg ++ accP
  have hdxA : DxAllInv true accA := hdxP.append (oxDerivAlg2 cfg :: mAlg)
  have hlA : accA.length = accP.length + 57 := by
    simp only [List.length_cons] at hlAlg; simp [accA]; omega
  have hidxAlg : OxI.idxGetG accA (accP.length + 56) = some (oxDerivAlg2 cfg) := by
    have h : accP.length + 56 = (mAlg ++ accP).length := by simp [accA] at hlA ⊢; omega
    rw [h]; exact idxGetI_cons_top _ _
  have hqG : (qrVal (if cfg.gHalf then (⟨1, 1⟩ : OxI.QR) else ⟨1, 0⟩) : ℝ) = gR := by
    cases hg : cfg.gHalf <;>
      dsimp only [gR] <;>
      simp only [hg, Bool.false_eq_true, ite_false, ite_true] <;> norm_num [qrVal]
  set t := accA.length
  let q0 : (Fin 6 → ℝ) → ℝ := fun _ => gR
  let q1 : (Fin 6 → ℝ) → ℝ := fun _ => gchi1R * gR
  let q2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * (Real.sqrt (deltaXY x) * 2)
  let q3 : (Fin 6 → ℝ) → ℝ := fun x => q2 x - dXPartY 4 x
  let q4 : (Fin 6 → ℝ) → ℝ := fun x => q2 x + dXPartY 4 x
  let q5 : (Fin 6 → ℝ) → ℝ := fun x => (q4 x)⁻¹
  let q6 : (Fin 6 → ℝ) → ℝ := fun x => q3 x * q5 x
  let q7 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (q6 x)
  let q8 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + q7 x
  let q9 : (Fin 6 → ℝ) → ℝ := fun x => q8 x * q1 x
  let q10 : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cBb : ℝ)
  let q11 : (Fin 6 → ℝ) → ℝ := fun x => q10 x - q9 x
  let q12 : (Fin 6 → ℝ) → ℝ := fun x => q11 x * Real.sqrt (deltaXY x)
  let q13 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivAlg2 cfg x + q12 x
  have s0' : evalOxFun6I accA (mkc (if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩)) = some q0 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]; rw [hqG]; rfl
  have s1' : evalOxFun6I ([q0] ++ accA) (mk2 4 47 t) = some q1 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_append _ accA 47 (by have := hdxA.hlen; omega), hdxA.pre.hGchi1,
        show t = accA.length + 0 from rfl, idxGetI_of_prefix _ accA 0 (by simp)]; rfl
  have s2' : evalOxFun6I ([q1, q0] ++ accA) (mk2 4 1 48) = some q2 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_append _ accA 1 (by have := hdxA.hlen; omega),
        show OxI.idxGetG accA 1 = some (fun x => x 1) from hdxA.pre.hy 1,
        idxGetI_append _ accA 48 (by have := hdxA.hlen; omega), hdxA.pre.h2SqrtD]; rfl
  have s3' : evalOxFun6I ([q2, q1, q0] ++ accA) (mk2 3 (t + 2) 93) = some q3 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ accA 2 (by simp),
      idxGetI_append _ accA 93 (by have := hdxA.hlen; omega), hdxA.hdx4]; rfl
  have s4' : evalOxFun6I ([q3, q2, q1, q0] ++ accA) (mk2 2 (t + 2) 93) = some q4 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ accA 2 (by simp),
      idxGetI_append _ accA 93 (by have := hdxA.hlen; omega), hdxA.hdx4]; rfl
  have s5' : evalOxFun6I ([q4, q3, q2, q1, q0] ++ accA) (mk2 5 (t + 4) 0) = some q5 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [idxGetI_of_prefix _ accA 4 (by
      simp)]; rfl
  have s6' : evalOxFun6I ([q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 3) (t + 5)) = some q6 :=
    by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ accA 3 (by simp), idxGetI_of_prefix _ accA 5 (by simp)]; rfl
  have s7' : evalOxFun6I ([q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 11 (t + 6) 0) = some q7 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [idxGetI_of_prefix _ accA 6 (by
      simp)]; rfl
  have s8' : evalOxFun6I ([q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2 44 (t + 7)) = some q8
    := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_append _ accA 44 (by have := hdxA.hlen; omega), hdxA.pre.hPi4, idxGetI_of_prefix _
      accA 7 (by simp)]; rfl
  have s9' : evalOxFun6I ([q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t + 8) (t + 1)) =
    some q9 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ accA 8 (by simp), idxGetI_of_prefix _ accA 1 (by simp)]; rfl
  have s10' : evalOxFun6I ([q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mkc cfg.cBb) = some
    q10 := rfl
  have s11' : evalOxFun6I ([q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 3 (t + 10)
    (t + 9)) = some q11 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ accA 10 (by simp), idxGetI_of_prefix _ accA 9 (by simp)]; rfl
  have s12' : evalOxFun6I ([q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 4 (t +
    11) 38) = some q12 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_of_prefix _ accA 11 (by simp),
      idxGetI_append _ accA 38 (by have := hdxA.hlen; omega), hdxA.pre.hsqrtD]; rfl
  have s13' : evalOxFun6I ([q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA) (mk2 2
    (accP.length + 56) (t + 12)) = some q13 := by
    dsimp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
    rw [idxGetI_append _ accA (accP.length + 56) (by omega), hidxAlg, idxGetI_of_prefix _ accA 12
      (by simp)]; rfl
  refine ⟨q13, [q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0] ++ accA, ?_, ?_⟩
  · unfold mkOxDerivNodes; dsimp only
    rw [ec0, ec1, ec2, ec3, ec4, ec5, ebAlg]
    have hlenAlg : (derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1
      accP.length).length = 57 := by
      unfold derivAlgBody heronUpsNodes; simp
    rw [hlenAlg, show accP.length + 57 - 1 = accP.length + 56 by omega, ← hlA]
    exact fold_append_chain (fold_append_chain hfPre hfAlg)
      (fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3'
        (fold_cons_eq s4' (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7'
          (fold_cons_eq s8' (fold_cons_eq s9' (fold_cons_eq s10' (fold_cons_eq s11'
            (fold_cons_eq s12' (fold_cons_eq s13' rfl))))))))))))))
  · intro x hx
    unfold oxDerivTarget
    -- Only need `q8 x = dihYPerm 1 x`, i.e., `pi/4 + arctan((den - dX4)/(den + dX4)) = pi/2 +
    -- arctan(-dX4 / den)`!
    have hD50 := hroot.delta_ge50 x hx
    have hDpos : 0 < deltaXY x := by unfold deltaXY; linarith
    have hy1 : 0 < x 1 := hroot.coord_pos x hx 1
    have hden_pos : 0 < q2 x := by
      dsimp only [q2]
      exact mul_pos hy1 (mul_pos (Real.sqrt_pos.mpr hDpos) (by norm_num))
    have hd4_pos : 0 < dXPartY 4 x := hd2 rfl x hx
    set tt : ℝ := -(dXPartY 4 x) / q2 x
    have htt_lt : tt < 1 := by
      have : tt < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd4_pos) hden_pos
      linarith
    have hv_eq : q6 x = (tt + 1) * (1 - tt)⁻¹ := by
      dsimp only [q6, q5, q4, q3, tt]
      have hden_ne : q2 x ≠ 0 := ne_of_gt hden_pos
      have hsum_ne : q2 x + dXPartY 4 x ≠ 0 := ne_of_gt (by linarith)
      field_simp [hden_ne, hsum_ne]; ring
    have hq8 : q8 x = dihYPerm 1 x := by
      dsimp only [q8, q7]
      rw [hv_eq, arctan_shift_lo htt_lt]
      unfold dihYPerm
      rw [dihY_eq_atn hy1 (by rw [g4d_deltaX_p231564]; exact hDpos),
          g4d_deltaX_p231564, dXPartY_eq_dX4_4, sqrt_4_sq_mul hy1]
      have : q2 x = 2 * x 1 * Real.sqrt (deltaXY x) := by
        dsimp only [q2]
        ring
      simp only [tt, this, deltaXY, div_eq_mul_inv]
    dsimp only [q13, q12, q11, q10, q9, q1]
    rw [hq8]

/-- Master evaluation theorem for `mkOxDerivNodes` across ALL 4 modes (`d4Alg`, `d4Full`, `d1`,
`d2`)! -/
theorem mkOxDerivNodes_eval {cfg : OxDebtCfg} {root : CBox6} (hroot : DerivRootCond cfg root)
    (mode : OxDerivMode) (hd2 : DerivD2Cond mode root) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxDerivNodes mode cfg s0 s1 s2 s3) [] = some (f :: rest) ∧
      (∀ x, root.mem x → f x = oxDerivTarget mode cfg x) := by
  obtain ⟨witness⟩ := fold_derivPrefix cfg (mode != .d4Alg) s0 s1 s2 s3
  cases mode with
  | d4Alg => exact evalDerivNodesD4Alg s0 s1 s2 s3 witness
  | d4Full => exact evalDerivNodesD4Full s0 s1 s2 s3 witness
  | d1 => exact evalDerivNodesD1 s0 s1 s2 s3 witness
  | d2 => exact evalDerivNodesD2 hroot hd2 s0 s1 s2 s3 witness

theorem mkOxDerivNodes_vocab (mode : OxDerivMode) (cfg : OxDebtCfg) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkOxDerivNodes mode cfg s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  have hdx1 : ∀ i1 i2 i3 i4 i5 i6 b, ∀ nd ∈ dxOneNodes i1 i2 i3 i4 i5 i6 b, nd.op ≤ 7 ∨ nd.op = 11
    := by
    intro i1 i2 i3 i4 i5 i6 b nd hnd; unfold dxOneNodes at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [mk2, mkc, mks, mk7]; decide)
  have hhu : ∀ a b c base, ∀ nd ∈ heronUpsNodes a b c base, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro a b c base nd hnd; unfold heronUpsNodes at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [mk2, mkc, mks, mk7]; decide)
  have hcb : ∀ il iz k n b base, ∀ nd ∈ derivCoefBlock il iz k n b base, nd.op ≤ 7 ∨ nd.op = 11 :=
    by
    intro il iz k n b base nd hnd; unfold derivCoefBlock at hnd
    cases il <;> cases iz <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd <;>
      rcases hnd with rfl | rfl | rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
  have halg : ∀ j opp dxJ a1 a2 da1 da2 b1 b2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ base,
      ∀ nd ∈ derivAlgBody cfg j opp dxJ a1 a2 da1 da2 b1 b2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ base,
      nd.op ≤ 7 ∨ nd.op = 11 := by
    intro j opp dxJ a1 a2 da1 da2 b1 b2 db1 db2 cOpp cA1 cA2 cB1 cB2 cJ base nd hnd
    unfold derivAlgBody at hnd; simp only [List.mem_append] at hnd
    rcases hnd with (h | h) | h
    · exact hhu _ _ _ _ nd h
    · exact hhu _ _ _ _ nd h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [mk2, mkc, mks, mk7]; decide)
  have hpre : ∀ ns, ∀ nd ∈ derivPreludeNodes ns s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro ns nd hnd; unfold derivPreludeNodes at hnd
    cases ns <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        at hnd <;>
      rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
  have hdx : ∀ nd ∈ dxAllNodes, nd.op ≤ 7 ∨ nd.op = 11 := by
    intro nd hnd; unfold dxAllNodes at hnd; simp only [List.mem_append] at hnd
    rcases hnd with (((((h | h) | h) | h) | h) | h) <;> exact hdx1 _ _ _ _ _ _ _ nd h
  intro nd hnd
  cases mode
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
    · cases hbm : cfg.hasBump
      · simp only [hbm, Bool.not_false, ↓reduceIte, List.not_mem_nil] at h
      · simp only [hbm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [mk2, mkc, mks, mk7]; decide)
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
    · cases hbm : cfg.hasBump
      · simp only [hbm, Bool.not_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
      · simp only [hbm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [mk2, mkc]; decide)
  · unfold mkOxDerivNodes at hnd; dsimp only at hnd; simp only [List.mem_append] at hnd
    rcases hnd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact hpre _ nd h
    · exact hdx nd h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact hcb _ _ _ _ _ _ nd h
    · exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> (dsimp only [mk2, mkc, mks, mk7]; decide)

/-! ## 4. Soundness of `checkCompactTree` (V4) and `checkPlainTree` -/

/-- Generic soundness of `checkCompactTree` for ANY V4-invariant function `F`. -/
theorem checkCompactTree_sound_gen (F : (Fin 6 → ℝ) → ℝ)
    (hperm : ∀ (p : Fin 3) (x : Fin 6 → ℝ), F (fun i => x (oxIdxOf p i)) = F x)
    (certBoxes : Array CBox6)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, (certBoxes[idx]).mem x → 0 < F x) :
    ∀ (t : CompactTree) (cur : CBox6),
      checkCompactTree certBoxes cur t = true →
      ∀ x, cur.mem x → 0 < F x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkCompactTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact hcert idx hlt x (boxSubB_mem_cbox hchk hx)
  | .mirror p idx, cur, hchk, x, hx => by
      simp only [checkCompactTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact ox_perm_subbox_pos_cbox (oxIdxOf p) (hperm p) hchk (hcert idx hlt) x hx
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkCompactTree, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrVal c : ℝ) with hle | hge
      · refine checkCompactTree_sound_gen F hperm certBoxes hcert l (boxSplitLeft cur d c) hchk.1 x
          (fun i => ?_)
        by_cases hid : i = d
        · subst hid
          simpa only [boxSplitLeft, eq_self, ite_true] using And.intro (hx i).1 hle
        · simpa only [boxSplitLeft, ite_eq_right hid] using hx i
      · refine checkCompactTree_sound_gen F hperm certBoxes hcert r (boxSplitRight cur d c) hchk.2 x
          (fun i => ?_)
        by_cases hid : i = d
        · subst hid
          simpa only [boxSplitRight, eq_self, ite_true] using And.intro hge (hx i).2
        · simpa only [boxSplitRight, ite_eq_right hid] using hx i

/-- Generic soundness of `checkPlainTree` for ANY function `F` (no symmetry needed). -/
theorem checkPlainTree_sound_gen (F : (Fin 6 → ℝ) → ℝ) (certBoxes : Array CBox6)
    (hcert : ∀ idx (h : idx < certBoxes.size), ∀ x, (certBoxes[idx]).mem x → 0 < F x) :
    ∀ (t : CompactTree) (cur : CBox6),
      checkPlainTree certBoxes cur t = true →
      ∀ x, cur.mem x → 0 < F x
  | .cert idx, cur, hchk, x, hx => by
      simp only [checkPlainTree] at hchk
      cases hget : certBoxes[idx]? with
      | none => rw [hget] at hchk; cases hchk
      | some cb =>
        rw [hget] at hchk
        have hlt : idx < certBoxes.size := by
          cases Decidable.em (idx < certBoxes.size) with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
        have hcb : certBoxes[idx] = cb := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        rw [← hcb] at hchk
        exact hcert idx hlt x (boxSubB_mem_cbox hchk hx)
  | .mirror _ _, _, hchk, _, _ => by simp [checkPlainTree] at hchk
  | .node d c l r, cur, hchk, x, hx => by
      simp only [checkPlainTree, Bool.and_eq_true] at hchk
      rcases le_total (x d) (qrVal c : ℝ) with hle | hge
      · refine checkPlainTree_sound_gen F certBoxes hcert l (boxSplitLeft cur d c) hchk.1 x
          (fun i => ?_)
        by_cases hid : i = d
        · subst hid
          simpa only [boxSplitLeft, eq_self, ite_true] using And.intro (hx i).1 hle
        · simpa only [boxSplitLeft, ite_eq_right hid] using hx i
      · refine checkPlainTree_sound_gen F certBoxes hcert r (boxSplitRight cur d c) hchk.2 x
          (fun i => ?_)
        by_cases hid : i = d
        · subst hid
          simpa only [boxSplitRight, eq_self, ite_true] using And.intro hge (hx i).2
        · simpa only [boxSplitRight, ite_eq_right hid] using hx i

/-! ## 5. Parameter dominance (`B`, `cBb`), MVT pinning (`y4`, `y1`), & 7-Orbit Wing-Slab Reduction
-/

/-- `d4Alg > 0` implies `d4Full > 0` on `y4 >= 2*h0` (since `KB*(y4/2 - h0)*sqrt(Delta) >= 0`). -/
theorem oxDeriv4_full_of_alg {cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (h3 : 2 * h0 ≤ x 3) (hd : 0 < deltaXY x)
    (halg : 0 < oxDerivTarget .d4Alg cfg x) :
    0 < oxDerivTarget .d4Full cfg x := by
  unfold oxDerivTarget at halg ⊢
  cases cfg.hasBump
  · simpa using halg
  · simp only [ite_true]
    have hterm : 0 ≤ ((x 3 * (1 / 2) - 63 / 50) * (125000 / 106929 : ℝ)) * Real.sqrt (deltaXY x) :=
      by
      have h1 : (0 : ℝ) ≤ x 3 * (1 / 2) - 63 / 50 := by unfold h0 at h3; linarith
      have h2 : (0 : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_nonneg _
      positivity
    linarith

/-- B-monotonicity of `oxDerivAlg4`: increasing `cB` strictly increases `oxDerivAlg4`
(since its coefficient is `2 * x 3 * x 0 > 0`). One shared `d4Alg` cert covers 7 debts! -/
theorem oxDerivAlg4_mono_B {cfg1 cfg2 : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg1.gHalf = cfg2.gHalf) (hlm : cfg1.lmMask = cfg2.lmMask)
    (hB : (qrVal cfg1.cB : ℝ) ≤ (qrVal cfg2.cB : ℝ))
    (hx0 : 0 < x 0) (hx3 : 0 < x 3)
    (h1 : 0 < oxDerivTarget .d4Alg cfg1 x) :
    0 < oxDerivTarget .d4Alg cfg2 x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfg1 k x = oxDerivCoef cfg2 k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg2 0 x - oxDerivCoef cfg1 0 x = (qrVal cfg2.cB : ℝ) - (qrVal cfg1.cB : ℝ)
    := by
    unfold oxDerivCoef; simp [hg, hlm]
  have hdiff : oxDerivTarget .d4Alg cfg2 x - oxDerivTarget .d4Alg cfg1 x =
      2 * x 3 * x 0 * ((qrVal cfg2.cB : ℝ) - (qrVal cfg1.cB : ℝ)) := by
    unfold oxDerivTarget oxDerivAlg4
    rw [← hg, ← hc_other 1 (by decide), ← hc_other 2 (by decide),
        ← hc_other 3 (by decide), ← hc_other 4 (by decide), ← hc_other 5 (by decide)]
    have h0' : oxDerivCoef cfg2 0 x = oxDerivCoef cfg1 0 x + ((qrVal cfg2.cB : ℝ) - (qrVal cfg1.cB :
      ℝ)) := by
      linarith [hc0]
    rw [h0']; ring
  have hnn : 0 ≤ 2 * x 3 * x 0 * ((qrVal cfg2.cB : ℝ) - (qrVal cfg1.cB : ℝ)) := by
    have : 0 ≤ (qrVal cfg2.cB : ℝ) - (qrVal cfg1.cB : ℝ) := by linarith
    positivity
  linarith

/-- `(cB, cBb)`-monotonicity of `oxDerivTarget .d2`: DECREASING `cB` and INCREASING `cBb`
increases `∂F/∂y2` (since `cB`'s coefficient in `alg2` is `-2 * x 1 * x 0 * dX_2 / U015 < 0`!).
One shared `d2` cert covers 6 debts (`i9,10,11,12,13,15`) and one covers `i0,i1`! -/
theorem oxDeriv2_mono_B_Bb {cfgRef cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfgRef.gHalf = cfg.gHalf) (hlm : cfgRef.lmMask = cfg.lmMask)
    (hB : (qrVal cfg.cB : ℝ) ≤ (qrVal cfgRef.cB : ℝ))
    (hBb : (qrVal cfgRef.cBb : ℝ) ≤ (qrVal cfg.cBb : ℝ))
    (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hU : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hdX2 : 0 < dXPartY 2 x) (hD : 0 < deltaXY x)
    (href : 0 < oxDerivTarget .d2 cfgRef x) :
    0 < oxDerivTarget .d2 cfg x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 → oxDerivCoef cfgRef k x = oxDerivCoef cfg k x := by
    intro k hk; unfold oxDerivCoef; simp [hg, hlm, hk]
  have hc0 : oxDerivCoef cfg 0 x - oxDerivCoef cfgRef 0 x = (qrVal cfg.cB : ℝ) - (qrVal cfgRef.cB :
    ℝ) := by
    unfold oxDerivCoef; simp [hg, hlm]
  have hdiff : oxDerivTarget .d2 cfg x - oxDerivTarget .d2 cfgRef x =
      2 * x 1 * x 0 * dXPartY 2 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ *
        ((qrVal cfgRef.cB : ℝ) - (qrVal cfg.cB : ℝ))
      + ((qrVal cfg.cBb : ℝ) - (qrVal cfgRef.cBb : ℝ)) * Real.sqrt (deltaXY x) := by
    unfold oxDerivTarget oxDerivAlg2
    rw [← hg, ← hc_other 1 (by decide), ← hc_other 2 (by decide),
        ← hc_other 3 (by decide), ← hc_other 4 (by decide), ← hc_other 5 (by decide)]
    have h0' : oxDerivCoef cfg 0 x = oxDerivCoef cfgRef 0 x + ((qrVal cfg.cB : ℝ) - (qrVal cfgRef.cB
      : ℝ)) := by
      linarith [hc0]
    rw [h0']; ring
  have h1 : 0 ≤ 2 * x 1 * x 0 * dXPartY 2 x * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ *
      ((qrVal cfgRef.cB : ℝ) - (qrVal cfg.cB : ℝ)) := by
    have : 0 ≤ (qrVal cfgRef.cB : ℝ) - (qrVal cfg.cB : ℝ) := by linarith
    positivity
  have h2 : 0 ≤ ((qrVal cfg.cBb : ℝ) - (qrVal cfgRef.cBb : ℝ)) * Real.sqrt (deltaXY x) := by
    have : 0 ≤ (qrVal cfg.cBb : ℝ) - (qrVal cfgRef.cBb : ℝ) := by linarith
    have : 0 ≤ Real.sqrt (deltaXY x) := Real.sqrt_nonneg _
    positivity
  linarith

/-- MVT monotonicity along coordinate `j`: if `f(t) = oxGenFCfg cfg (update x j t)` is continuous
on `[a, b]` and has nonnegative derivative on `(a, b)`, then `f a ≤ f b`. -/
private theorem ox_mvt_coord_le (cfg : OxDebtCfg) (x : Fin 6 → ℝ) (j : Fin 6) {a b : ℝ} (hab : a ≤
  b)
    (hcont : ∀ t ∈ Set.Icc a b, ContinuousAt (fun s => oxGenFCfg cfg (Function.update x j s)) t)
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ d : ℝ,
      HasDerivAt (fun s => oxGenFCfg cfg (Function.update x j s)) d t ∧ 0 ≤ d) :
    oxGenFCfg cfg (Function.update x j a) ≤ oxGenFCfg cfg (Function.update x j b) := by
  have hmono : MonotoneOn (fun s => oxGenFCfg cfg (Function.update x j s)) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hcont t ht).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hderiv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hd0⟩ := hderiv t ht
      rw [hd.deriv]; exact hd0
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- **PIN `y4` (`j = 3`) TO `root.lo 3`** (collapses 6D → 5D)! -/
theorem oxDebt_pin_y4 (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask3 : cfg.lmMask 3 = false)
    (hd4 : ∀ x, root.mem x → 0 < oxDerivTarget .d4Full cfg x)
    (hface : ∀ x, (pinLoBox root 3).mem x → 0 < oxGenFCfg cfg x) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := by
  intro x hx
  set a : ℝ := (qrVal (root.lo 3) : ℝ)
  have hax : a ≤ x 3 := (hx 3).1
  have hmem_t : ∀ t ∈ Set.Icc a (x 3), root.mem (Function.update x 3 t) := by
    intro t ht i
    by_cases hi : i = 3
    · subst hi; simp only [Function.update_self]
      exact ⟨ht.1, le_trans ht.2 (hx 3).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hle : oxGenFCfg cfg (Function.update x 3 a) ≤ oxGenFCfg cfg (Function.update x 3 (x 3)) := by
    refine ox_mvt_coord_le cfg x 3 hax ?_ ?_
    · intro t ht
      have hmt := hmem_t t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 3 t) 3 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 3 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 3 t) 3 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 3 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have h2h0_a : 2 * h0 ≤ a := by
        have hma := hmem_t a ⟨le_rfl, hax⟩
        have hlm3 := hroot.lm_ok _ hma 3
        simp only [hmask3, Bool.false_eq_true, ite_false, Function.update_self] at hlm3
        exact hlm3
      have h3gt : 2 * h0 < Function.update x 3 t 3 := by simp only [Function.update_self]; linarith
        [ht.1]
      have hdv := oxGenFCfg_hasDerivAt_y4 cfg (Function.update x 3 t) hmask3
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h3gt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd4 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (pinLoBox root 3).mem (Function.update x 3 a) := by
    intro i; by_cases hi : i = 3
    · subst hi; simp [pinLoBox, a]
    · change (qrVal (root.lo i) : ℝ) ≤ Function.update x 3 a i ∧
        Function.update x 3 a i ≤ (qrVal (if i = 3 then root.lo 3 else root.hi i) : ℝ)
      rw [Function.update_of_ne hi, ite_eq_right hi]
      exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-- **PIN `y1` (`j = 0`) TO `root.lo 0`** (collapses 5D → 4D)! -/
theorem oxDebt_pin_y1 (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root) (hmask0 : cfg.lmMask 0 = false)
    (hd1 : ∀ x, root.mem x → 0 < oxDerivTarget .d1 cfg x)
    (hface : ∀ x, (pinLoBox root 0).mem x → 0 < oxGenFCfg cfg x) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := by
  intro x hx
  set a : ℝ := (qrVal (root.lo 0) : ℝ)
  have hax : a ≤ x 0 := (hx 0).1
  have hmem_t : ∀ t ∈ Set.Icc a (x 0), root.mem (Function.update x 0 t) := by
    intro t ht i
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]
      exact ⟨ht.1, le_trans ht.2 (hx 0).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hle : oxGenFCfg cfg (Function.update x 0 a) ≤ oxGenFCfg cfg (Function.update x 0 (x 0)) := by
    refine ox_mvt_coord_le cfg x 0 hax ?_ ?_
    · intro t ht
      have hmt := hmem_t t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 0 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 0 t) 0 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 0 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 0 t) 0 (hroot.coord_pos _ hmt) hD
    · intro t ht
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 0 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 0 t) 0 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 0 t) := by
        unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
      have h2h0_a : 2 * h0 ≤ a := by
        have hma := hmem_t a ⟨le_rfl, hax⟩
        have hlm0 := hroot.lm_ok _ hma 0
        simp only [hmask0, Bool.false_eq_true, ite_false, Function.update_self] at hlm0
        exact hlm0
      have h0gt : 2 * h0 < Function.update x 0 t 0 := by simp only [Function.update_self]; linarith
        [ht.1]
      have hdv := oxGenFCfg_hasDerivAt_y1 cfg (Function.update x 0 t) hmask0
        (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h0gt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd1 _ hmt)) (Real.sqrt_nonneg _)
  rw [Function.update_eq_self] at hle
  have hface_mem : (pinLoBox root 0).mem (Function.update x 0 a) := by
    intro i; by_cases hi : i = 0
    · subst hi; simp [pinLoBox, a]
    · change (qrVal (root.lo i) : ℝ) ≤ Function.update x 0 a i ∧
        Function.update x 0 a i ≤ (qrVal (if i = 0 then root.lo 0 else root.hi i) : ℝ)
      rw [Function.update_of_ne hi, ite_eq_right hi]
      exact hx i
  exact lt_of_lt_of_le (hface _ hface_mem) hle

/-- Single-step wing pin along `y2` (`j = 1`) for `x 1 ≤ cut` using `hd2`. -/
private theorem ox_wing_pin_y2 (cfg : OxDebtCfg) (root : CBox6) (cut : OxI.QR)
    (hroot : DerivRootCond cfg root) (hmask1 : cfg.lmMask 1 = true)
    (hlo1 : root.lo 1 = ⟨2, 0⟩) (hcut_lt : (qrVal cut : ℝ) < 2 * h0)
    (hd2 : ∀ x, (wingSlabD2Box root cut).mem x → 0 < oxDerivTarget .d2 cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x) (hx1_le : x 1 ≤ (qrVal cut : ℝ)) :
    oxGenFCfg cfg (Function.update x 1 2) ≤ oxGenFCfg cfg x := by
  have h2x : (2 : ℝ) ≤ x 1 := by
    have := (hx 1).1; rw [hlo1] at this
    simpa only [show qrVal (⟨2, 0⟩ : OxI.QR) = 2 by norm_num [qrVal], Rat.cast_ofNat] using this
  have hmem_t : ∀ t ∈ Set.Icc (2 : ℝ) (x 1), (wingSlabD2Box root cut).mem (Function.update x 1 t) :=
    by
    intro t ht i
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, wingSlabD2Box, ite_true, hlo1]
      rw [show (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 by norm_num [qrVal]]
      exact ⟨ht.1, le_trans ht.2 hx1_le⟩
    · simp only [Function.update_of_ne hi, wingSlabD2Box, hi, ite_false]; exact hx i
  have hmem_r : ∀ t ∈ Set.Icc (2 : ℝ) (x 1), root.mem (Function.update x 1 t) := by
    intro t ht i
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, hlo1]
      rw [show (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 by norm_num [qrVal]]
      exact ⟨ht.1, le_trans ht.2 (hx 1).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hle := ox_mvt_coord_le cfg x 1 h2x (fun t ht => by
      have hmt := hmem_r t ht
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 1 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 1 t) 1 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 1 t) := by
        unfold deltaXY
        linarith [hroot.delta_ge50 _ hmt]
      simpa only [Function.update_self] using
        continuousAt_oxGenFCfg_coord cfg (Function.update x 1 t) 1 (hroot.coord_pos _ hmt) hD)
    (fun t ht => by
      have hmt := hmem_t t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hmr := hmem_r t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hupd : (fun s => oxGenFCfg cfg (Function.update x 1 s)) =
          (fun s => oxGenFCfg cfg (Function.update (Function.update x 1 t) 1 s)) := by
        funext s; simp [Function.update_idem]
      rw [hupd]
      have hD : 0 < deltaXY (Function.update x 1 t) := by
        unfold deltaXY
        linarith [hroot.delta_ge50 _ hmr]
      have h1lt : Function.update x 1 t 1 < 2 * h0 := by
        simp only [Function.update_self]; linarith [ht.2, hx1_le, hcut_lt]
      have hdv := oxGenFCfg_hasDerivAt_y2 cfg (Function.update x 1 t) hmask1
        (hroot.coord_pos _ hmr) hD (hroot.lm_ok _ hmr) h1lt
      refine ⟨_, by simpa only [Function.update_self] using hdv, ?_⟩
      exact div_nonneg (le_of_lt (hd2 _ hmt)) (Real.sqrt_nonneg _))
  rwa [Function.update_eq_self] at hle

/-- **MASTER 7-ORBIT V4 WING-SLAB REDUCTION THEOREM**:
Given `d2 > 0` on `y2 ∈ [2, cut]` (with symmetric wing bounds `[2, hiW]` on `y2,y3,y5,y6`),
collapses ANY 5D/4D box `root` into **7 tiny V4-orbit boxes** (`0R`, `1R`, `2R_12`, `2R_14`,
`2R_15`, `3R`, `4R`) — reducing face leaf counts by **10×–50×**! -/
theorem oxDebt_wing_slab_7orbits (cfg : OxDebtCfg) (root : CBox6) (cut : OxI.QR)
    (hroot : DerivRootCond cfg root) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = ⟨2, 0⟩ ∧ root.lo 2 = ⟨2, 0⟩ ∧ root.lo 4 = ⟨2, 0⟩ ∧ root.lo 5 = ⟨2, 0⟩)
    (hhiW : root.hi 2 = root.hi 1 ∧ root.hi 4 = root.hi 1 ∧ root.hi 5 = root.hi 1)
    (hcut_lt : (qrVal cut : ℝ) < 2 * h0)
    (hd2 : ∀ x, (wingSlabD2Box root cut).mem x → 0 < oxDerivTarget .d2 cfg x)
    (h0R : ∀ x, (wingOrbitBox root cut false false false false).mem x → 0 < oxGenFCfg cfg x)
    (h1R : ∀ x, (wingOrbitBox root cut true false false false).mem x → 0 < oxGenFCfg cfg x)
    (h2a : ∀ x, (wingOrbitBox root cut true true false false).mem x → 0 < oxGenFCfg cfg x)
    (h2b : ∀ x, (wingOrbitBox root cut true false true false).mem x → 0 < oxGenFCfg cfg x)
    (h2c : ∀ x, (wingOrbitBox root cut true false false true).mem x → 0 < oxGenFCfg cfg x)
    (h3R : ∀ x, (wingOrbitBox root cut true true true false).mem x → 0 < oxGenFCfg cfg x)
    (h4R : ∀ x, (wingOrbitBox root cut true true true true).mem x → 0 < oxGenFCfg cfg x) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := by
  have hmem_perm : ∀ (p : Fin 3) {y : Fin 6 → ℝ}, root.mem y → root.mem (fun i => y (oxIdxOf p i))
    := by
    intro p y hy i
    match p with
    | ⟨0, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.1, ← hloW.2.1, ← hhiW.1]; exact hy 2
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.2.1, ← hloW.1, hhiW.1]; exact hy 1
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.2.2.1, ← hloW.2.2.2, hhiW.2.1, ←
        hhiW.2.2]; exact hy 5
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.2.2.2, ← hloW.2.2.1, hhiW.2.2, ←
        hhiW.2.1]; exact hy 4
    | ⟨1, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.1, ← hloW.2.2.1, ← hhiW.2.1]; exact hy 4
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.2.1, ← hloW.2.2.2, hhiW.1, ← hhiW.2.2];
        exact hy 5
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.2.2.1, ← hloW.1, hhiW.2.1]; exact hy 1
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.2.2.2, ← hloW.2.1, hhiW.2.2, ← hhiW.1];
        exact hy 2
    | ⟨2, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.1, ← hloW.2.2.2, ← hhiW.2.2]; exact hy 5
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.2.1, ← hloW.2.2.1, hhiW.1, ← hhiW.2.1];
        exact hy 4
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.2.2.1, ← hloW.2.1, hhiW.2.1, ← hhiW.1];
        exact hy 2
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.2.2.2, ← hloW.1, hhiW.2.2]; exact hy 1
  -- Wing pin helper for any of the 4 wings via V4 symmetry!
  have hpin_w : ∀ (w : Fin 6), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) →
      ∀ {y : Fin 6 → ℝ}, root.mem y → y w ≤ (qrVal cut : ℝ) →
        oxGenFCfg cfg (Function.update y w 2) ≤ oxGenFCfg cfg y := by
    intro w hw y hy hyw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 hy hyw
    · have h1 := ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 (hmem_perm ⟨0, by
      decide⟩ hy) hyw
      rw [oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨0, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 2 2) (oxIdxOf ⟨0, by decide⟩ i) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨0, by decide⟩] at h1; exact h1
    · have h1 := ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 (hmem_perm ⟨1, by
      decide⟩ hy) hyw
      rw [oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨1, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 4 2) (oxIdxOf ⟨1, by decide⟩ i) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨1, by decide⟩] at h1; exact h1
    · have h1 := ox_wing_pin_y2 cfg root cut hroot hmask1 hloW.1 hcut_lt hd2 (hmem_perm ⟨2, by
      decide⟩ hy) hyw
      rw [oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ y] at h1
      have hupd : Function.update (fun i => y (oxIdxOf ⟨2, by decide⟩ i)) 1 2 =
          fun i => (Function.update y 5 2) (oxIdxOf ⟨2, by decide⟩ i) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, oxGenFCfg_perm_pub cfg ⟨2, by decide⟩] at h1; exact h1
  have h2_mem : ∀ (w : Fin 6) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) {y : Fin 6 → ℝ},
      root.mem y → root.mem (Function.update y w 2) := by
    intro w hw y hy i
    by_cases hi : i = w
    · subst hi; simp only [Function.update_self]
      have h2le : (2 : ℝ) ≤ y i := hroot.coord_ge2 y hy i
      have hwlo : root.lo i = ⟨2, 0⟩ := by
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · exact hloW.1
        · exact hloW.2.1
        · exact hloW.2.2.1
        · exact hloW.2.2.2
      rw [hwlo, show (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 by norm_num [qrVal]]
      exact ⟨by norm_num, le_trans h2le (hy i).2⟩
    · simp only [Function.update_of_ne hi]; exact hy i
  -- Apply wing pinning sequentially to w = 1, 2, 4, 5!
  intro x hx
  set cR : ℝ := (qrVal cut : ℝ)
  let step : Fin 6 → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun w y => if y w ≤ cR then Function.update y w 2
    else y
  have hstep : ∀ (w : Fin 6) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) (y : Fin 6 → ℝ),
      root.mem y →
      root.mem (step w y) ∧ oxGenFCfg cfg (step w y) ≤ oxGenFCfg cfg y ∧
      (step w y w = 2 ∨ cR ≤ step w y w) ∧ (∀ j ≠ w, step w y j = y j) := by
    intro w hw y hy
    dsimp only [step]
    split_ifs with hle
    · refine ⟨h2_mem w hw hy, hpin_w w hw hy hle, Or.inl (by simp), fun j hj =>
      Function.update_of_ne hj 2 y⟩
    · refine ⟨hy, le_rfl, Or.inr (le_of_not_ge hle), fun _ _ => rfl⟩
  obtain ⟨hm1, hle1, hc1, heq1⟩ := hstep 1 (Or.inl rfl) x hx
  set y1 := step 1 x
  obtain ⟨hm2, hle2, hc2, heq2⟩ := hstep 2 (Or.inr (Or.inl rfl)) y1 hm1
  set y2 := step 2 y1
  obtain ⟨hm4, hle4, hc4, heq4⟩ := hstep 4 (Or.inr (Or.inr (Or.inl rfl))) y2 hm2
  set y4 := step 4 y2
  obtain ⟨hm5, hle5, hc5, heq5⟩ := hstep 5 (Or.inr (Or.inr (Or.inr rfl))) y4 hm4
  set z := step 5 y4
  have hz_le : oxGenFCfg cfg z ≤ oxGenFCfg cfg x := le_trans hle5 (le_trans hle4 (le_trans hle2
    hle1))
  have hz1 : z 1 = 2 ∨ cR ≤ z 1 := by
    rw [heq5 1 (by decide), heq4 1 (by decide), heq2 1 (by decide)]; exact hc1
  have hz2 : z 2 = 2 ∨ cR ≤ z 2 := by
    rw [heq5 2 (by decide), heq4 2 (by decide)]; exact hc2
  have hz4 : z 4 = 2 ∨ cR ≤ z 4 := by
    rw [heq5 4 (by decide)]; exact hc4
  have hz5 : z 5 = 2 ∨ cR ≤ z 5 := hc5
  -- Helper to prove `0 < oxGenFCfg cfg z` from an orbit box + optional V4 permutation!
  have horb : ∀ (m1 m2 m4 m5 : Bool) (y : Fin 6 → ℝ),
      root.mem y →
      (if m1 then cR ≤ y 1 else y 1 = 2) →
      (if m2 then cR ≤ y 2 else y 2 = 2) →
      (if m4 then cR ≤ y 4 else y 4 = 2) →
      (if m5 then cR ≤ y 5 else y 5 = 2) →
      (wingOrbitBox root cut m1 m2 m4 m5).mem y := by
    intro m1 m2 m4 m5 y hy hb1 hb2 hb4 hb5 i
    have hq2 : (qrVal (⟨2, 0⟩ : OxI.QR) : ℝ) = 2 := by norm_num [qrVal]
    fin_cases i
    · exact hy 0
    · change (qrVal (if m1 then cut else ⟨2, 0⟩) : ℝ) ≤ y 1 ∧ y 1 ≤ (qrVal (if m1 then root.hi 1
      else ⟨2, 0⟩) : ℝ)
      cases m1
      · simp only [Bool.false_eq_true, ite_false] at hb1 ⊢; rw [hq2, hb1]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb1 ⊢; exact ⟨hb1, (hy 1).2⟩
    · change (qrVal (if m2 then cut else ⟨2, 0⟩) : ℝ) ≤ y 2 ∧ y 2 ≤ (qrVal (if m2 then root.hi 2
      else ⟨2, 0⟩) : ℝ)
      cases m2
      · simp only [Bool.false_eq_true, ite_false] at hb2 ⊢; rw [hq2, hb2]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb2 ⊢; exact ⟨hb2, (hy 2).2⟩
    · exact hy 3
    · change (qrVal (if m4 then cut else ⟨2, 0⟩) : ℝ) ≤ y 4 ∧ y 4 ≤ (qrVal (if m4 then root.hi 4
      else ⟨2, 0⟩) : ℝ)
      cases m4
      · simp only [Bool.false_eq_true, ite_false] at hb4 ⊢; rw [hq2, hb4]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb4 ⊢; exact ⟨hb4, (hy 4).2⟩
    · change (qrVal (if m5 then cut else ⟨2, 0⟩) : ℝ) ≤ y 5 ∧ y 5 ≤ (qrVal (if m5 then root.hi 5
      else ⟨2, 0⟩) : ℝ)
      cases m5
      · simp only [Bool.false_eq_true, ite_false] at hb5 ⊢; rw [hq2, hb5]; exact ⟨le_rfl, le_rfl⟩
      · simp only [ite_true] at hb5 ⊢; exact ⟨hb5, (hy 5).2⟩
  have hpos_z : 0 < oxGenFCfg cfg z := by
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> rcases hz4 with h4 | h4 <;> rcases hz5
      with h5 | h5
    · -- F F F F -> 0R
      exact h0R z (horb false false false false z hm5 h1 h2 h4 h5)
    · -- F F F T -> p2 -> T F F F (1R)
      rw [← oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ z]
      exact h1R _ (horb true false false false _ (hmem_perm ⟨2, by decide⟩ hm5) h5 h4 h2 h1)
    · -- F F T F -> p1 -> T F F F (1R)
      rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ z]
      exact h1R _ (horb true false false false _ (hmem_perm ⟨1, by decide⟩ hm5) h4 h5 h1 h2)
    · -- F F T T -> p1 -> T T F F (2a)
      rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ z]
      exact h2a _ (horb true true false false _ (hmem_perm ⟨1, by decide⟩ hm5) h4 h5 h1 h2)
    · -- F T F F -> p0 -> T F F F (1R)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h1R _ (horb true false false false _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- F T F T -> p0 -> T F T F (2b)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h2b _ (horb true false true false _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- F T T F -> p0 -> T F F T (2c)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h2c _ (horb true false false true _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- F T T T -> p2 -> T T T F (3R)
      rw [← oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ z]
      exact h3R _ (horb true true true false _ (hmem_perm ⟨2, by decide⟩ hm5) h5 h4 h2 h1)
    · -- T F F F -> 1R
      exact h1R z (horb true false false false z hm5 h1 h2 h4 h5)
    · -- T F F T -> 2c
      exact h2c z (horb true false false true z hm5 h1 h2 h4 h5)
    · -- T F T F -> 2b
      exact h2b z (horb true false true false z hm5 h1 h2 h4 h5)
    · -- T F T T -> p1 -> T T T F (3R)
      rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ z]
      exact h3R _ (horb true true true false _ (hmem_perm ⟨1, by decide⟩ hm5) h4 h5 h1 h2)
    · -- T T F F -> 2a
      exact h2a z (horb true true false false z hm5 h1 h2 h4 h5)
    · -- T T F T -> p0 -> T T T F (3R)
      rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ z]
      exact h3R _ (horb true true true false _ (hmem_perm ⟨0, by decide⟩ hm5) h2 h1 h5 h4)
    · -- T T T F -> 3R
      exact h3R z (horb true true true false z hm5 h1 h2 h4 h5)
    · -- T T T T -> 4R
      exact h4R z (horb true true true true z hm5 h1 h2 h4 h5)
  exact lt_of_lt_of_le hpos_z hz_le

end Kepler.Nli.Engines.OxCompact
