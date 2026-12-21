/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesFold
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps

/-!
# Analytic Ext Sound

Kepler.Nli.Certs.Tier1Diet.AnalyticExtSound — Mathlib Soundness for `AnalyticExtCore`.

Proves `AEncl` soundness for all 6 extension evaluators (`evalEulerTaumAJ`, `evalCleanDerivAJ`,
`evalDirtyDerivAJ`, `evalD1AlgQuadAJ`, `evalD234LtAJ`, `evalDeltaLtAJ`) plus `checkLpTreeExt_sound`
and `checkSimTreeExt_sound`, directly reusing `Kepler.Nli.Engines.LpCompact.AnalyticLpSound`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.AnalyticExt

open OxI
open Kepler.Text
open Kepler.Assembly (delta234X)
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ_def
  qrVal_le qrVal_lt deltaXY dihYPerm)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Kepler.Nli.Tier1Diet.W64b5b (SimTreeL2Plus)
open Filter
open scoped Topology BigOperators


/-! ## 1. Primitive `AJ` Enclosures -/

private theorem boxMid_mem_ext {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    boxMemV2 b (boxMidV2 b) := fun i => by
  have hle := qrToQ_le_R (List.all_eq_true.mp hv i (List.mem_finRange i))
  have hm := qrMid_toQ_v2 (b.lo i) (b.hi i)
  dsimp only [boxMidV2]; rw [hm]; push_cast; constructor <;> linarith

private theorem siMem_zero_ext : siMem SI.zero 0 := by simp [siMem]

private theorem siMem_eq_ext {s : SI} {a b : ℝ} (h : siMem s a) (he : b = a) : siMem s b := he ▸ h

private theorem eFour_mem : siMem eFour 4 := by
  exact siMem_eq_ext (siMem_packQR56K ⟨4, 0⟩) (by norm_num [qrToQ_def])
private theorem eEight_mem : siMem eEight 8 := by
  exact siMem_eq_ext (siMem_packQR56K ⟨8, 0⟩) (by norm_num [qrToQ_def])
private theorem eSixteen_mem : siMem eSixteen 16 := by
  exact siMem_eq_ext (siMem_packQR56K ⟨16, 0⟩) (by norm_num [qrToQ_def])
private theorem e3969_625_mem : siMem e3969_625 (3969 / 625 : ℝ) := by
  exact siMem_eq_ext (siMem_packQR56K ⟨3969, 624⟩) (by norm_num [qrToQ_def])

private theorem afgSet_get (k : Fin 6) (v : SI) (i : Fin 6) :
    afgGet (afgSet k.val v) i = if i = k then v else .zero := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem afhDiag_get (k : Fin 6) (v : SI) (i j : Fin 6) :
    afhGet (afhDiag k.val v) i j = if i = k ∧ j = k then v else .zero := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

private theorem aConst_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) {cI : SI} {c : ℝ}
    (hc : siMem cI c) : AEncl b (fun _ => c) (aConst cI) :=
  ⟨hv, fun _ _ => contDiffAt_const, hc,
   fun i => by rw [partial1_const_lp]; fin_cases i <;> exact siMem_zero_ext,
   fun i j ξ _ => by rw [partial2_const_lp]; fin_cases i <;> fin_cases j <;> exact siMem_zero_ext⟩

private theorem mkCoordAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) :
    AEncl b (fun x => x k) (mkCoordAJ k.val ((mkSBox56 b).c.get k)) := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  refine ⟨hv, fun x _ => (contDiff_coord6_lp k).contDiffAt, hb.c_mem k, ?_, ?_⟩
  · intro i; rw [partial1_coord6]; change siMem (afgGet (afgSet k.val lOne) i) _
    rw [afgSet_get]; split_ifs <;> [exact lOne_mem; exact siMem_zero_ext]
  · intro i j ξ _; rw [partial2_coord6]; fin_cases i <;> fin_cases j <;> exact siMem_zero_ext

private theorem mkSqCoordAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) :
    let box := mkSBox56 b
    let yk := box.c.get k
    AEncl b (fun x => x k * x k) (mkSqCoordAJ k.val yk (siMul56K yk yk)) := by
  intro box yk
  have hb : SBoxOk box b := mkSBox56_ok hv
  refine ⟨hv, fun x _ => (contDiff_coord6_lp k).contDiffAt.mul (contDiff_coord6_lp k).contDiffAt,
    siMem_mul56K (hb.c_mem k) (hb.c_mem k), ?_, ?_⟩
  · intro i; rw [partial1_sq_coord6]; change siMem (afgGet (afgSet k.val (siDblK yk)) i) _
    rw [afgSet_get]; split_ifs <;> [exact siMem_dblK (hb.c_mem k); exact siMem_zero_ext]
  · intro i j ξ _; rw [partial2_sq_coord6]; change siMem (afhGet (afhDiag k.val lTwo) i j) _
    rw [afhDiag_get]; split_ifs <;> [exact lTwo_mem; exact siMem_zero_ext]

private theorem mkRhoAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6)
    {aS : SI} {a : ℝ} (ha : siMem aS a) :
    AEncl b (fun x => (1 + (x k - 2) * ((25 / 13 : ℝ) * const1)) + a)
      (mkRhoAJ k.val ((mkSBox56 b).c.get k) aS) := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  set sR : ℝ := (25 / 13 : ℝ) * const1
  refine ⟨hv, fun x _ => by fun_prop,
    siMem_addK (siMem_addK lOne_mem (siMem_mul56K (siMem_subK (hb.c_mem k) lTwo_mem) lRhoSlope_mem))
      ha, ?_, ?_⟩
  · intro i
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ => (1 + (y k - 2) * sR) + a) _ (boxMidV2 b) :=
      (((hasFDerivAt_const (1 : ℝ) _).add (((hasFDerivAt_coord6 k _).sub_const 2).mul_const
        sR)).add_const a)
    unfold partial1; rw [hd.fderiv]
    change siMem (afgGet (afgSet k.val lRhoSlope) i) _
    rw [afgSet_get]
    by_cases h : i = k
    · subst h; simp [coord]; exact siMem_eq_ext lRhoSlope_mem (by ring)
    · simp [coord, h]; exact siMem_zero_ext
  · intro i j ξ _
    have hp1 : (fun y : Fin 6 → ℝ => partial1 i (fun z => (1 + (z k - 2) * sR) + a) y) =
        fun _ => if i = k then sR else 0 := by
      funext y
      have hd : HasFDerivAt (fun z : Fin 6 → ℝ => (1 + (z k - 2) * sR) + a) _ y :=
        (((hasFDerivAt_const (1 : ℝ) _).add (((hasFDerivAt_coord6 k _).sub_const 2).mul_const
          sR)).add_const a)
      unfold partial1; rw [hd.fderiv]
      by_cases h : i = k
      · subst h; simp [coord]
      · simp [coord, h]
    unfold partial2; rw [hp1, fderiv_const_apply]
    change siMem _ ((0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (coord j))
    rw [show (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (coord j) = 0 from rfl]
    fin_cases i <;> fin_cases j <;> exact siMem_zero_ext

private theorem mkInvCoordAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) (k : Fin 6) {R : AJ}
    (hok : mkInvCoordAJ k.val ((mkSBox56 b).c.get k)
      (ziInfL ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) = some R) :
    (∀ x, boxMemV2 b x → 0 < x k) ∧ AEncl b (fun x => (x k)⁻¹) R := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  unfold mkInvCoordAJ at hok
  obtain ⟨iv, hiv, hok⟩ := opt_some_lp hok
  obtain ⟨ib, hib, hok⟩ := opt_some_lp hok
  injection hok with hR; subst hR
  rw [siInvPos56K_eq] at hiv hib
  have hY_mem : ∀ x, boxMemV2 b x →
      siMem (ziInfL ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) (x k) :=
    fun x hx => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  have hpos : ∀ x, boxMemV2 b x → 0 < x k := fun x hx => (siMem_invPos56 hib (hY_mem x hx)).1
  have hiv_m := (siMem_invPos56 hiv (hb.c_mem k)).2
  have hinv_f : ∀ (y : Fin 6 → ℝ), 0 < y k →
      HasFDerivAt (fun z : Fin 6 → ℝ => (z k)⁻¹) (-(y k ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ)
        k) y :=
    fun y hy => (hasDerivAt_inv (ne_of_gt hy)).comp_hasFDerivAt y (hasFDerivAt_coord6 k y)
  refine ⟨hpos, hv, fun x hx => (contDiff_coord6_lp k).contDiffAt.inv (ne_of_gt (hpos x hx)),
    hiv_m, ?_, ?_⟩
  · intro i
    have hm := hpos _ (boxMid_mem_ext hv)
    have hd := hinv_f (boxMidV2 b) hm
    unfold partial1; rw [hd.fderiv]
    change siMem (afgGet (afgSet k.val (siNegK (siMul56K iv iv))) i) _
    rw [afgSet_get]
    by_cases h : i = k
    · subst h; simp [coord]; exact siMem_eq_ext (siMem_negK (siMem_mul56K hiv_m hiv_m)) (by
      field_simp [ne_of_gt hm])
    · simp [coord, h]; exact siMem_zero_ext
  · intro i j ξ hξ
    have ho : ∀ᶠ y in 𝓝 ξ, 0 < y k :=
      (contDiff_coord6_lp k).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos ξ hξ))
    have hev : (fun y => partial1 i (fun z : Fin 6 → ℝ => (z k)⁻¹) y) =ᶠ[𝓝 ξ]
        fun y => if i = k then -((y k)⁻¹ * (y k)⁻¹) else 0 := by
      filter_upwards [ho] with y hy
      unfold partial1; rw [(hinv_f y hy).fderiv]
      by_cases h : i = k
      · subst h; simp [coord]; field_simp [ne_of_gt hy]
      · simp [coord, h]
    unfold partial2; rw [hev.fderiv_eq]
    change siMem (afhGet (afhDiag k.val (siDblK (siMul56K (siMul56K ib ib) ib))) i j) _
    rw [afhDiag_get]
    have hib_m := (siMem_invPos56 hib (hY_mem ξ hξ)).2
    by_cases hi : i = k
    · subst hi; simp only [↓reduceIte, true_and]
      have hne : ξ i ≠ 0 := ne_of_gt (hpos ξ hξ)
      have hfi := hinv_f ξ (hpos ξ hξ)
      have hd2 := (hfi.mul hfi).neg
      have hfn_eq : (fun y : Fin 6 → ℝ => -((y i)⁻¹ * (y i)⁻¹)) = -((fun z => (z i)⁻¹) * fun z => (z
        i)⁻¹) := rfl
      rw [hfn_eq, hd2.fderiv]
      by_cases hj : j = i
      · subst hj; simp [coord]
        exact siMem_eq_ext (siMem_dblK (siMem_mul56K (siMem_mul56K hib_m hib_m) hib_m)) (by
          field_simp [hne])
      · simp [coord, hj]
        exact siMem_zero_ext
    · simp only [hi, ↓reduceIte, false_and, fderiv_const_apply]
      exact siMem_zero_ext

private theorem aMulExt_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x * g x) (aMulExt (mkSBox56 b) A B) :=
  aMulWithL_encl hA hB
    (fun x hx => (aCalcVBPBL_mem hA hx).1) (fun i x hx => (aCalcVBPBL_mem hA hx).2 i)
    (fun x hx => (aCalcVBPBL_mem hB hx).1) (fun i x hx => (aCalcVBPBL_mem hB hx).2 i)

private theorem aAddConst_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {cI : SI} {c : ℝ} (hc : siMem cI c) :
    AEncl b (fun x => f x + c) (aAddConst A cI) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add contDiffAt_const
  v_mem := siMem_addK hA.v_mem hc
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) contDiffAt_const i]
    rw [partial1_const_lp, add_zero]; exact hA.g_mem i
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) contDiffAt_const j i]
    rw [partial2_const_lp, add_zero]; exact hA.e_mem i j ξ hξ

private theorem mkUpsAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    let box := mkSBox56 b
    let y0 := box.c.get i0; let y1 := box.c.get i1; let y2 := box.c.get i2
    let Y0 := ziInfL y0 (box.w.get i0); let Y1 := ziInfL y1 (box.w.get i1); let Y2 := ziInfL y2
      (box.w.get i2)
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    AEncl b (fun x => upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2))
      (mkUpsAJ i0.val i1.val i2.val y0 y1 y2 Y0 Y1 Y2 x0 x1 x2 X0 X1 X2) := by
  intro box y0 y1 y2 Y0 Y1 Y2 x0 x1 x2 X0 X1 X2
  have hb : SBoxOk box b := mkSBox56_ok hv
  set fU : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)
  have hY : ∀ (k : Fin 6) x, boxMemV2 b x → siMem (ziInfL (box.c.get k) (box.w.get k)) (x k) :=
    fun k x hx => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  have hX : ∀ (k : Fin 6) x, boxMemV2 b x →
      siMem (siMul56K (ziInfL (box.c.get k) (box.w.get k)) (ziInfL (box.c.get k) (box.w.get k))) (x
        k * x k) :=
    fun k x hx => siMem_mul56K (hY k x hx) (hY k x hx)
  have hx : ∀ k : Fin 6, siMem (siMul56K (box.c.get k) (box.c.get k)) (boxMidV2 b k * boxMidV2 b k)
    :=
    fun k => siMem_mul56K (hb.c_mem k) (hb.c_mem k)
  have hp1_f : ∀ i x, partial1 i fU x =
      if i = i0 then 4 * x i0 * (x i1 * x i1 + x i2 * x i2 - x i0 * x i0)
      else if i = i1 then 4 * x i1 * (x i0 * x i0 + x i2 * x i2 - x i1 * x i1)
      else if i = i2 then 4 * x i2 * (x i0 * x i0 + x i1 * x i1 - x i2 * x i2)
      else 0 := fun i x => by
    have s := hasFDerivAt_sq6
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ =>
        2 * (y i0 * y i0 * (y i1 * y i1) + y i0 * y i0 * (y i2 * y i2) + y i1 * y i1 * (y i2 * y
          i2)) -
        (y i0 * y i0 * (y i0 * y i0) + y i1 * y i1 * (y i1 * y i1) + y i2 * y i2 * (y i2 * y i2))) _
          x :=
      (((((s i0 x).mul (s i1 x)).add ((s i0 x).mul (s i2 x))).add ((s i1 x).mul (s i2 x))).const_mul
        2).sub
        ((((s i0 x).mul (s i0 x)).add ((s i1 x).mul (s i1 x))).add ((s i2 x).mul (s i2 x)))
    unfold partial1
    rw [show fU = fun y : Fin 6 → ℝ =>
        2 * (y i0 * y i0 * (y i1 * y i1) + y i0 * y i0 * (y i2 * y i2) + y i1 * y i1 * (y i2 * y
          i2)) -
        (y i0 * y i0 * (y i0 * y i0) + y i1 * y i1 * (y i1 * y i1) + y i2 * y i2 * (y i2 * y i2))
          from
        by funext y; unfold fU upsX; ring, hd.fderiv]
    by_cases e0 : i = i0
    · subst e0; simp [coord, h01, h02]; ring
    · by_cases e1 : i = i1
      · subst e1; simp [coord, e0, h12]; ring
      · by_cases e2 : i = i2
        · subst e2; simp [coord, e0, e1]; ring
        · simp [coord, e0, e1, e2]
  refine ⟨hv, fun x _ => by unfold fU upsX; fun_prop, ?_, ?_, ?_⟩
  · unfold fU upsX
    exact siMem_eq_ext
      (siMem_subK
        (siMem_dblK (siMem_addK (siMem_addK (siMem_mul56K (hx i0) (hx i1)) (siMem_mul56K (hx i0) (hx
          i2))) (siMem_mul56K (hx i1) (hx i2))))
        (siMem_addK (siMem_addK (siMem_mul56K (hx i0) (hx i0)) (siMem_mul56K (hx i1) (hx i1)))
          (siMem_mul56K (hx i2) (hx i2))))
      (by ring)
  · intro i; rw [hp1_f i (boxMidV2 b)]
    unfold mkUpsAJ; dsimp only
    have hg_if : ∀ (a b c : Nat) (g0 g1 g2 : SI),
        afgGet ⟨if 0 == a then g0 else if 0 == b then g1 else if 0 == c then g2 else .zero,
                if 1 == a then g0 else if 1 == b then g1 else if 1 == c then g2 else .zero,
                if 2 == a then g0 else if 2 == b then g1 else if 2 == c then g2 else .zero,
                if 3 == a then g0 else if 3 == b then g1 else if 3 == c then g2 else .zero,
                if 4 == a then g0 else if 4 == b then g1 else if 4 == c then g2 else .zero,
                if 5 == a then g0 else if 5 == b then g1 else if 5 == c then g2 else .zero⟩ i =
        if i.val == a then g0 else if i.val == b then g1 else if i.val == c then g2 else .zero := by
      intro a b c g0 g1 g2; fin_cases i <;> rfl
    rw [hg_if]
    by_cases e0 : i = i0
    · subst e0; simp only [beq_self_eq_true, ↓reduceIte]
      exact siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i) (siMem_subK (siMem_addK
        (hx i1) (hx i2)) (hx i))))) (by ring)
    · by_cases e1 : i = i1
      · subst e1; simp only [beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne e0), Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, e0]
        exact siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i) (siMem_subK
          (siMem_addK (hx i0) (hx i2)) (hx i))))) (by ring)
      · by_cases e2 : i = i2
        · subst e2; simp only [beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne e0),
          beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne e1), Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte, e0, e1]
          exact siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i) (siMem_subK
            (siMem_addK (hx i0) (hx i1)) (hx i))))) (by ring)
        · simp only [beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne e0), beq_eq_false_iff_ne.mpr
          (Fin.val_ne_of_ne e1), beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne e2), Bool.false_eq_true,
          ↓reduceIte, e0, e1, e2]
          exact siMem_zero_ext
  · intro i j ξ hξ
    have hd_p1 : partial2 j i fU ξ =
        if i = i0 then
          if j = i0 then 4 * (ξ i1 * ξ i1 + ξ i2 * ξ i2 - (2 * (ξ i0 * ξ i0) + ξ i0 * ξ i0))
          else if j = i1 then 8 * (ξ i0 * ξ i1)
          else if j = i2 then 8 * (ξ i0 * ξ i2) else 0
        else if i = i1 then
          if j = i1 then 4 * (ξ i0 * ξ i0 + ξ i2 * ξ i2 - (2 * (ξ i1 * ξ i1) + ξ i1 * ξ i1))
          else if j = i0 then 8 * (ξ i0 * ξ i1)
          else if j = i2 then 8 * (ξ i1 * ξ i2) else 0
        else if i = i2 then
          if j = i2 then 4 * (ξ i0 * ξ i0 + ξ i1 * ξ i1 - (2 * (ξ i2 * ξ i2) + ξ i2 * ξ i2))
          else if j = i0 then 8 * (ξ i0 * ξ i2)
          else if j = i1 then 8 * (ξ i1 * ξ i2) else 0
        else 0 := by
      unfold partial2; rw [show (fun y => partial1 i fU y) = _ from funext (hp1_f i)]
      have c := hasFDerivAt_coord6; have s := hasFDerivAt_sq6
      by_cases e0 : i = i0
      · subst e0; simp only [↓reduceIte]
        have hd := ((c i ξ).const_mul 4).mul (((s i1 ξ).add (s i2 ξ)).sub (s i ξ))
        rw [show (fun y : Fin 6 → ℝ => 4 * y i * (y i1 * y i1 + y i2 * y i2 - y i * y i)) =
          ((fun y => 4 * y i) * (((fun y => y i1 * y i1) + fun y => y i2 * y i2) - fun y => y i * y
              i)) from rfl,
          hd.fderiv]
        by_cases f0 : j = i
        · subst f0; simp [coord, h01, h02]; ring
        · by_cases f1 : j = i1
          · subst f1; simp [coord, f0, h12]; ring
          · by_cases f2 : j = i2
            · subst f2; simp [coord, f0, f1]; ring
            · simp [coord, f0, f1, f2]
      · by_cases e1 : i = i1
        · subst e1; simp only [e0, ↓reduceIte]
          have hd := ((c i ξ).const_mul 4).mul (((s i0 ξ).add (s i2 ξ)).sub (s i ξ))
          rw [show (fun y : Fin 6 → ℝ => 4 * y i * (y i0 * y i0 + y i2 * y i2 - y i * y i)) =
            ((fun y => 4 * y i) * (((fun y => y i0 * y i0) + fun y => y i2 * y i2) - fun y => y i *
                y i)) from rfl,
            hd.fderiv]
          by_cases f1 : j = i
          · subst f1; simp [coord, h01.symm, h12]; ring
          · by_cases f0 : j = i0
            · subst f0; simp [coord, f1, h02]; ring
            · by_cases f2 : j = i2
              · subst f2; simp [coord, f1, f0]; ring
              · simp [coord, f1, f0, f2]
        · by_cases e2 : i = i2
          · subst e2; simp only [e0, e1, ↓reduceIte]
            have hd := ((c i ξ).const_mul 4).mul (((s i0 ξ).add (s i1 ξ)).sub (s i ξ))
            rw [show (fun y : Fin 6 → ℝ => 4 * y i * (y i0 * y i0 + y i1 * y i1 - y i * y i)) =
              ((fun y => 4 * y i) * (((fun y => y i0 * y i0) + fun y => y i1 * y i1) - fun y => y i
                  * y i)) from rfl,
              hd.fderiv]
            by_cases f2 : j = i
            · subst f2; simp [coord, h02.symm, h12.symm]; ring
            · by_cases f0 : j = i0
              · subst f0; simp [coord, f2, h01]; ring
              · by_cases f1 : j = i1
                · subst f1; simp [coord, f2, f0]; ring
                · simp [coord, f2, f0, f1]
          · simp [e0, e1, e2]
    rw [hd_p1]; unfold mkUpsAJ; dsimp only
    have hgetH : ∀ (a b c : Nat) (d00 d11 d22 m10 m20 m21 : SI),
        let g := fun (p q : Nat) =>
          if p == a && q == a then d00
          else if p == b && q == b then d11
          else if p == c && q == c then d22
          else if (p == a && q == b) || (p == b && q == a) then m10
          else if (p == a && q == c) || (p == c && q == a) then m20
          else if (p == b && q == c) || (p == c && q == b) then m21
          else .zero
        afhGet ⟨g 0 0, g 1 0, g 1 1, g 2 0, g 2 1, g 2 2, g 3 0, g 3 1, g 3 2, g 3 3,
                g 4 0, g 4 1, g 4 2, g 4 3, g 4 4, g 5 0, g 5 1, g 5 2, g 5 3, g 5 4, g 5 5⟩ i j = g
                  i.val j.val := by
      intro a b c d00 d11 d22 m10 m20 m21 g
      have hgs : ∀ p q, g p q = g q p := fun p q => by
        dsimp only [g]
        simp only [Bool.or_comm, Bool.and_comm]
      match i, j with
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => rfl
      | 0, 1 => exact hgs 1 0
      | 0, 2 => exact hgs 2 0
      | 0, 3 => exact hgs 3 0
      | 0, 4 => exact hgs 4 0
      | 0, 5 => exact hgs 5 0
      | 1, 2 => exact hgs 2 1
      | 1, 3 => exact hgs 3 1
      | 1, 4 => exact hgs 4 1
      | 1, 5 => exact hgs 5 1
      | 2, 3 => exact hgs 3 2
      | 2, 4 => exact hgs 4 2
      | 2, 5 => exact hgs 5 2
      | 3, 4 => exact hgs 4 3
      | 3, 5 => exact hgs 5 3
      | 4, 5 => exact hgs 5 4
    have hsi_helper : ∀ (d00 d11 d22 m10 m20 m21 : SI)
        (hm00 : siMem d00 (4 * (ξ i1 * ξ i1 + ξ i2 * ξ i2 - (2 * (ξ i0 * ξ i0) + ξ i0 * ξ i0))))
        (hm11 : siMem d11 (4 * (ξ i0 * ξ i0 + ξ i2 * ξ i2 - (2 * (ξ i1 * ξ i1) + ξ i1 * ξ i1))))
        (hm22 : siMem d22 (4 * (ξ i0 * ξ i0 + ξ i1 * ξ i1 - (2 * (ξ i2 * ξ i2) + ξ i2 * ξ i2))))
        (hm10 : siMem m10 (8 * (ξ i0 * ξ i1)))
        (hm20 : siMem m20 (8 * (ξ i0 * ξ i2)))
        (hm21 : siMem m21 (8 * (ξ i1 * ξ i2))),
        siMem (if i.val == i0.val && j.val == i0.val then d00
          else if i.val == i1.val && j.val == i1.val then d11
          else if i.val == i2.val && j.val == i2.val then d22
          else if (i.val == i0.val && j.val == i1.val) || (i.val == i1.val && j.val == i0.val) then
            m10
          else if (i.val == i0.val && j.val == i2.val) || (i.val == i2.val && j.val == i0.val) then
            m20
          else if (i.val == i1.val && j.val == i2.val) || (i.val == i2.val && j.val == i1.val) then
            m21
          else .zero)
          (if i = i0 then
            if j = i0 then 4 * (ξ i1 * ξ i1 + ξ i2 * ξ i2 - (2 * (ξ i0 * ξ i0) + ξ i0 * ξ i0))
            else if j = i1 then 8 * (ξ i0 * ξ i1)
            else if j = i2 then 8 * (ξ i0 * ξ i2) else 0
          else if i = i1 then
            if j = i1 then 4 * (ξ i0 * ξ i0 + ξ i2 * ξ i2 - (2 * (ξ i1 * ξ i1) + ξ i1 * ξ i1))
            else if j = i0 then 8 * (ξ i0 * ξ i1)
            else if j = i2 then 8 * (ξ i1 * ξ i2) else 0
          else if i = i2 then
            if j = i2 then 4 * (ξ i0 * ξ i0 + ξ i1 * ξ i1 - (2 * (ξ i2 * ξ i2) + ξ i2 * ξ i2))
            else if j = i0 then 8 * (ξ i0 * ξ i2)
            else if j = i1 then 8 * (ξ i1 * ξ i2) else 0
          else 0) := by
      intro d00 d11 d22 m10 m20 m21 hm00 hm11 hm22 hm10 hm20 hm21
      have h01' : i0.val ≠ i1.val := Fin.val_ne_of_ne h01
      have h02' : i0.val ≠ i2.val := Fin.val_ne_of_ne h02
      have h12' : i1.val ≠ i2.val := Fin.val_ne_of_ne h12
      have h10' : i1.val ≠ i0.val := h01'.symm
      have h20' : i2.val ≠ i0.val := h02'.symm
      have h21' : i2.val ≠ i1.val := h12'.symm
      have hb_f : ∀ {x y : Nat}, x ≠ y → (x == y) = false := fun h => beq_false_of_ne h
      have hb_t : ∀ {x : Nat}, (x == x) = true := fun {x} => beq_self_eq_true x
      by_cases ei0 : i = i0
      · rw [ei0]; simp only [↓reduceIte, hb_t, Bool.true_and]
        by_cases ej0 : j = i0
        · rw [ej0]; simp only [↓reduceIte, hb_t]; exact hm00
        · have ej0' : j.val ≠ i0.val := Fin.val_ne_of_ne ej0
          simp only [ej0, hb_f ej0', ↓reduceIte]
          by_cases ej1 : j = i1
          · rw [ej1]; simp only [↓reduceIte, hb_f h01', hb_f h02', hb_t, Bool.and_true,
            Bool.true_and, Bool.or_true, Bool.true_or]; exact hm10
          · have ej1' : j.val ≠ i1.val := Fin.val_ne_of_ne ej1
            simp only [ej1, ↓reduceIte]
            by_cases ej2 : j = i2
            · rw [ej2]; simp only [↓reduceIte, hb_f h01', hb_f h02', hb_f h21', hb_t,
              Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true,
              Bool.true_or, Bool.false_eq_true]; exact hm20
            · have ej2' : j.val ≠ i2.val := Fin.val_ne_of_ne ej2
              simp only [ej2, hb_f h01', hb_f h02', hb_f ej1', hb_f ej2', Bool.and_false,
                Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; exact siMem_zero_ext
      · have ei0' : i.val ≠ i0.val := Fin.val_ne_of_ne ei0
        simp only [ei0, hb_f ei0', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases ei1 : i = i1
        · rw [ei1]; simp only [↓reduceIte, hb_f h10', Bool.false_and, Bool.false_eq_true]
          by_cases ej1 : j = i1
          · rw [ej1]; simp only [↓reduceIte, hb_t, Bool.and_self]; exact hm11
          · have ej1' : j.val ≠ i1.val := Fin.val_ne_of_ne ej1
            simp only [ej1, hb_f h12', hb_f ej1', Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            by_cases ej0 : j = i0
            · rw [ej0]; simp only [↓reduceIte, hb_f h12', hb_t, Bool.and_self, Bool.or_true,
              Bool.true_or, Bool.false_and, Bool.false_eq_true]; exact hm10
            · have ej0' : j.val ≠ i0.val := Fin.val_ne_of_ne ej0
              simp only [ej0, hb_f ej0', Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte]
              by_cases ej2 : j = i2
              · rw [ej2]; simp only [↓reduceIte, hb_f h12', hb_f h10', hb_f h20', hb_t,
                Bool.and_self, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or,
                Bool.false_eq_true]; exact hm21
              · have ej2' : j.val ≠ i2.val := Fin.val_ne_of_ne ej2
                simp only [ej2, hb_f h12', hb_f h10', hb_f ej0', hb_f ej2', Bool.and_false,
                  Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; exact
                  siMem_zero_ext
        · have ei1' : i.val ≠ i1.val := Fin.val_ne_of_ne ei1
          simp only [ei1, ↓reduceIte, hb_f ei1', Bool.false_and, Bool.false_eq_true]
          by_cases ei2 : i = i2
          · rw [ei2]; simp only [↓reduceIte, hb_f h20', hb_f h21', Bool.false_and,
            Bool.false_eq_true]
            by_cases ej2 : j = i2
            · rw [ej2]; simp only [↓reduceIte, hb_t, Bool.and_self]; exact hm22
            · have ej2' : j.val ≠ i2.val := Fin.val_ne_of_ne ej2
              simp only [ej2, hb_f ej2', Bool.and_false, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte]
              by_cases ej0 : j = i0
              · rw [ej0]; simp only [↓reduceIte, hb_f h20', hb_f h21', hb_t, Bool.and_self,
                Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.false_eq_true];
                exact hm20
              · have ej0' : j.val ≠ i0.val := Fin.val_ne_of_ne ej0
                simp only [ej0, hb_f ej0', Bool.and_false, Bool.false_and, Bool.or_false,
                  ↓reduceIte]
                by_cases ej1 : j = i1
                · rw [ej1]; simp only [↓reduceIte, hb_f h20', hb_f h21', hb_t, Bool.and_self,
                  Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.false_eq_true];
                  exact hm21
                · have ej1' : j.val ≠ i1.val := Fin.val_ne_of_ne ej1
                  simp only [ej1, hb_f h20', hb_f h21', hb_f ej0', hb_f ej1', Bool.and_false,
                    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; exact
                    siMem_zero_ext
          · have ei2' : i.val ≠ i2.val := Fin.val_ne_of_ne ei2
            simp only [ei2, hb_f ei0', hb_f ei1', hb_f ei2', Bool.false_and, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte]
            exact siMem_zero_ext
    rw [hgetH i0.val i1.val i2.val]
    exact hsi_helper _ _ _ _ _ _
      (siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX i1 ξ hξ) (hX i2 ξ hξ))
        (siMem_addK (siMem_dblK (hX i0 ξ hξ)) (hX i0 ξ hξ))))) (by ring))
      (siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX i0 ξ hξ) (hX i2 ξ hξ))
        (siMem_addK (siMem_dblK (hX i1 ξ hξ)) (hX i1 ξ hξ))))) (by ring))
      (siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX i0 ξ hξ) (hX i1 ξ hξ))
        (siMem_addK (siMem_dblK (hX i2 ξ hξ)) (hX i2 ξ hξ))))) (by ring))
      (siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY i0 ξ hξ) (hY i1 ξ hξ)))))
        (by ring))
      (siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY i0 ξ hξ) (hY i2 ξ hξ)))))
        (by ring))
      (siMem_eq_ext (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY i1 ξ hξ) (hY i2 ξ hξ)))))
        (by ring))

private theorem mkXrrAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (ia ib ic : Fin 6) {R : AJ}
    (hok : mkXrrAJ (mkSBox56 b) ia.val ib.val ic.val
      ((mkSBox56 b).c.get ia) ((mkSBox56 b).c.get ib) ((mkSBox56 b).c.get ic)
      (ziInfL ((mkSBox56 b).c.get ia) ((mkSBox56 b).w.get ia))
      (ziInfL ((mkSBox56 b).c.get ib) ((mkSBox56 b).w.get ib))
      (siMul56K ((mkSBox56 b).c.get ic) ((mkSBox56 b).c.get ic)) = some R) :
    (∀ x, boxMemV2 b x → 0 < x ia ∧ 0 < x ib) ∧ AEncl b (fun x => xrr (x ia) (x ib) (x ic)) R := by
  unfold mkXrrAJ at hok
  obtain ⟨invA, hia, hok⟩ := opt_some_lp hok
  obtain ⟨invB, hib, hok⟩ := opt_some_lp hok
  injection hok with hR; subst hR
  obtain ⟨hpA, hIA⟩ := mkInvCoordAJ_encl hv ia hia
  obtain ⟨hpB, hIB⟩ := mkInvCoordAJ_encl hv ib hib
  have hd := aSubL_encl (mkCoordAJ_encl hv ia) (mkCoordAJ_encl hv ib)
  have hnum := aMulKL_encl (aSubL_encl (mkSqCoordAJ_encl hv ic) (aMulExt_encl hd hd)) eFour_mem
  have hprod := aMulExt_encl hnum (aMulExt_encl hIA hIB)
  refine ⟨fun x hx => ⟨hpA x hx, hpB x hx⟩, aEncl_of_ev hprod fun x hx => ?_⟩
  have ho : ∀ᶠ y in 𝓝 x, 0 < y ia ∧ 0 < y ib := by
    filter_upwards [(contDiff_coord6_lp ia).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
      (hpA x hx)),
                    (contDiff_coord6_lp ib).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
                      (hpB x hx))]
      with y hya hyb; exact ⟨hya, hyb⟩
  filter_upwards [ho] with y ⟨hya, hyb⟩
  unfold xrr; field_simp [ne_of_gt hya, ne_of_gt hyb]; ring

/-! ## 2. Soundness of `evalD234LtAJ` and `evalDeltaLtAJ` -/

theorem evalDeltaLtAJ_encl (thresh : QR) {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    AEncl b (fun x => (qrToQ thresh : ℝ) - deltaXY x) (evalDeltaLtAJ thresh (mkSBox56 b)) := by
  have h := aAddConst_encl (aNegL_encl (mkDeltaAJ_encl hv)) (siMem_packQR56K thresh)
  exact aEncl_of_ev h (fun _ _ => Eventually.of_forall fun _ => by simp only [V2Sound.qrToQ,
    qrToQ_def]; ring)

theorem evalD234LtAJ_encl (thresh : QR) {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    AEncl b (fun x => (qrToQ thresh : ℝ) -
      yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3) (x 4)
        (x 5))
      (evalD234LtAJ thresh (mkSBox56 b)) := by
  have hb : SBoxOk (mkSBox56 b) b := mkSBox56_ok hv
  set a0R : ℝ := 3969 / 625
  set fD : (Fin 6 → ℝ) → ℝ := fun x => deltaX a0R (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4
  have hY : ∀ (k : Fin 6) x, boxMemV2 b x → siMem (ziInfL (mkSBox56 b |>.c.get k) (mkSBox56 b
    |>.w.get k)) (x k) :=
    fun k x hx => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  have hX : ∀ (k : Fin 6) x, boxMemV2 b x →
      siMem (siMul56K (ziInfL (mkSBox56 b |>.c.get k) (mkSBox56 b |>.w.get k))
                      (ziInfL (mkSBox56 b |>.c.get k) (mkSBox56 b |>.w.get k))) (x k * x k) :=
    fun k x hx => siMem_mul56K (hY k x hx) (hY k x hx)
  have hx : ∀ k : Fin 6, siMem (siMul56K (mkSBox56 b |>.c.get k) (mkSBox56 b |>.c.get k)) (boxMidV2
    b k * boxMidV2 b k) :=
    fun k => siMem_mul56K (hb.c_mem k) (hb.c_mem k)
  have hd1M : ∀ {X1 X2 X3 : SI} {x1 x2 x3 : ℝ}, siMem X1 x1 → siMem X2 x2 → siMem X3 x3 →
      siMem (siSubK (siAddK (siAddK (siMul56K (siSubK e3969_625 X2) X3) (siDblK (siDblK (siDblK
        X2)))) (siDblK (siDblK X3))) (siDblK (siDblK (siDblK X1))))
        ((a0R - x2) * x3 + 8 * x2 + 4 * x3 - 8 * x1) := fun h1 h2 h3 =>
    siMem_eq_ext (siMem_subK (siMem_addK (siMem_addK (siMem_mul56K (siMem_subK e3969_625_mem h2) h3)
      (siMem_dblK (siMem_dblK (siMem_dblK h2)))) (siMem_dblK (siMem_dblK h3))) (siMem_dblK
      (siMem_dblK (siMem_dblK h1)))) (by ring)
  have hd2M : ∀ {X1 X2 X3 : SI} {x1 x2 x3 : ℝ}, siMem X1 x1 → siMem X2 x2 → siMem X3 x3 →
      siMem (siSubK (siAddK (siAddK (siMul56K (siSubK e3969_625 X1) X3) (siDblK (siDblK (siDblK
        X1)))) (siDblK (siDblK X3))) (siDblK (siDblK (siDblK X2))))
        ((a0R - x1) * x3 + 8 * x1 + 4 * x3 - 8 * x2) := fun h1 h2 h3 =>
    siMem_eq_ext (siMem_subK (siMem_addK (siMem_addK (siMem_mul56K (siMem_subK e3969_625_mem h1) h3)
      (siMem_dblK (siMem_dblK (siMem_dblK h1)))) (siMem_dblK (siMem_dblK h3))) (siMem_dblK
      (siMem_dblK (siMem_dblK h2)))) (by ring)
  have hd3M : ∀ {X1 X2 X3 : SI} {x1 x2 x3 : ℝ}, siMem X1 x1 → siMem X2 x2 → siMem X3 x3 →
      siMem (siSubK (siSubK (siAddK (siMul56K e3969_625 (siSubK (siSubK (siAddK (siAddK eEight X1)
        X2) e3969_625) (siDblK X3))) (siDblK (siDblK (siAddK X1 X2)))) (siMul56K X1 X2)) eSixteen)
        (a0R * (8 - a0R + x1 + x2 - 2 * x3) + 4 * (x1 + x2) - x1 * x2 - 16) := fun h1 h2 h3 =>
    siMem_eq_ext (siMem_subK (siMem_subK (siMem_addK (siMem_mul56K e3969_625_mem (siMem_subK
      (siMem_subK (siMem_addK (siMem_addK eEight_mem h1) h2) e3969_625_mem) (siMem_dblK h3)))
      (siMem_dblK (siMem_dblK (siMem_addK h1 h2)))) (siMem_mul56K h1 h2)) eSixteen_mem) (by ring)
  have hp1_f : ∀ i x, partial1 i fD x = match i.val with
    | 1 => 2 * x 1 * ((a0R - x 2 * x 2) * (x 3 * x 3) + 8 * (x 2 * x 2) + 4 * (x 3 * x 3) - 8 * (x 1
      * x 1))
    | 2 => 2 * x 2 * ((a0R - x 1 * x 1) * (x 3 * x 3) + 8 * (x 1 * x 1) + 4 * (x 3 * x 3) - 8 * (x 2
      * x 2))
    | 3 => 2 * x 3 * (a0R * (8 - a0R + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3)) + 4 * (x 1 * x 1 + x
      2 * x 2) - (x 1 * x 1) * (x 2 * x 2) - 16)
    | _ => 0 := fun i x => by
    have s := hasFDerivAt_sq6
    have h1 := ((s 1 x).mul (s 2 x)).const_mul (4 * a0R)
    have h2 := ((((s 1 x).add (s 2 x)).sub (s 3 x)).pow 2).const_mul a0R
    have h3 := (s 1 x).mul (((s 2 x).add_const (a0R - 4)).pow 2)
    have h4 := (s 2 x).mul (((s 1 x).add_const (a0R - 4)).pow 2)
    have h5 := ((((s 1 x).add (s 2 x)).sub (s 3 x)).mul ((s 2 x).add_const (a0R - 4))).mul ((s 1
      x).add_const (a0R - 4))
    have hd_raw := (((h1.sub h2).sub h3).sub h4).add h5
    have hd : HasFDerivAt fD _ x := hd_raw.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by
        show deltaX a0R (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) 4 4 = _
        change _ = (4 * a0R * ((y 1 * y 1) * (y 2 * y 2)) - a0R * (y 1 * y 1 + y 2 * y 2 - y 3 * y
          3) ^ 2 -
          (y 1 * y 1) * (y 2 * y 2 + (a0R - 4)) ^ 2 - (y 2 * y 2) * (y 1 * y 1 + (a0R - 4)) ^ 2 +
          ((y 1 * y 1 + y 2 * y 2 - y 3 * y 3) * (y 2 * y 2 + (a0R - 4))) * (y 1 * y 1 + (a0R - 4)))
        unfold deltaX; ring)
    unfold partial1; rw [hd.fderiv]; fin_cases i <;> simp [coord] <;> ring
  let y1 := (mkSBox56 b).c.c1; let y2 := (mkSBox56 b).c.c2; let y3 := (mkSBox56 b).c.c3
  let w1 := (mkSBox56 b).w.w1; let w2 := (mkSBox56 b).w.w2; let w3 := (mkSBox56 b).w.w3
  let Y1 := ziInfL y1 w1; let Y2 := ziInfL y2 w2; let Y3 := ziInfL y3 w3
  let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2; let x3 := siMul56K y3 y3
  let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2; let X3 := siMul56K Y3 Y3
  let a0 := e3969_625; let c4 := eFour
  let a1 := siSubK (siAddK x1 x2) x3; let a2 := siSubK (siAddK a0 x2) c4; let a3 := siSubK (siAddK
    a0 x1) c4
  let dv := siAddK (siSubK (siSubK (siSubK (siDblK (siDblK (siMul56K a0 (siMul56K x1 x2))))
    (siMul56K a0 (siMul56K a1 a1))) (siMul56K x1 (siMul56K a2 a2))) (siMul56K x2 (siMul56K a3 a3)))
    (siMul56K (siMul56K a1 a2) a3)
  let d1 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 x2) x3) (siDblK (siDblK (siDblK x2))))
    (siDblK (siDblK x3))) (siDblK (siDblK (siDblK x1)))
  let d2 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 x1) x3) (siDblK (siDblK (siDblK x1))))
    (siDblK (siDblK x3))) (siDblK (siDblK (siDblK x2)))
  let d3 := siSubK (siSubK (siAddK (siMul56K a0 (siSubK (siSubK (siAddK (siAddK eEight x1) x2) a0)
    (siDblK x3))) (siDblK (siDblK (siAddK x1 x2)))) (siMul56K x1 x2)) eSixteen
  let g1 := siDblK (siMul56K y1 d1); let g2 := siDblK (siMul56K y2 d2); let g3 := siDblK (siMul56K
    y3 d3)
  let D1 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 X2) X3) (siDblK (siDblK (siDblK X2))))
    (siDblK (siDblK X3))) (siDblK (siDblK (siDblK X1)))
  let D2 := siSubK (siAddK (siAddK (siMul56K (siSubK a0 X1) X3) (siDblK (siDblK (siDblK X1))))
    (siDblK (siDblK X3))) (siDblK (siDblK (siDblK X2)))
  let D3 := siSubK (siSubK (siAddK (siMul56K a0 (siSubK (siSubK (siAddK (siAddK eEight X1) X2) a0)
    (siDblK X3))) (siDblK (siDblK (siAddK X1 X2)))) (siMul56K X1 X2)) eSixteen
  let h11 := siSubK (siDblK D1) (siDblK (siDblK (siDblK (siDblK (siDblK X1)))))
  let h22 := siSubK (siDblK D2) (siDblK (siDblK (siDblK (siDblK (siDblK X2)))))
  let h33 := siSubK (siDblK D3) (siDblK (siDblK (siDblK (siMul56K a0 X3))))
  let h21 := siMul56K (siDblK (siDblK (siMul56K Y2 Y1))) (siSubK (siAddK c4 c4) X3)
  let h31 := siMul56K (siDblK (siDblK (siMul56K Y3 Y1))) (siSubK (siAddK a0 c4) X2)
  let h32 := siMul56K (siDblK (siDblK (siMul56K Y3 Y2))) (siSubK (siAddK a0 c4) X1)
  have hD : AEncl b fD
      ⟨dv, ⟨.zero, g1, g2, g3, .zero, .zero⟩,
       ⟨.zero, .zero, h11, .zero, h21, h22, .zero, h31, h32, h33,
        .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩⟩ := by
    refine ⟨hv, fun x _ => by unfold fD deltaX; fun_prop, ?_, ?_, ?_⟩
    · unfold fD deltaX
      set a1 := siSubK (siAddK (siMul56K (mkSBox56 b |>.c.c1) (mkSBox56 b |>.c.c1)) (siMul56K
        (mkSBox56 b |>.c.c2) (mkSBox56 b |>.c.c2))) (siMul56K (mkSBox56 b |>.c.c3) (mkSBox56 b
        |>.c.c3))
      have ha1 := siMem_subK (siMem_addK (hx 1) (hx 2)) (hx 3)
      have ha2 := siMem_subK (siMem_addK e3969_625_mem (hx 2)) eFour_mem
      have ha3 := siMem_subK (siMem_addK e3969_625_mem (hx 1)) eFour_mem
      exact siMem_eq_ext
        (siMem_addK (siMem_subK (siMem_subK (siMem_subK (siMem_dblK (siMem_dblK (siMem_mul56K
          e3969_625_mem (siMem_mul56K (hx 1) (hx 2)))))
          (siMem_mul56K e3969_625_mem (siMem_mul56K ha1 ha1))) (siMem_mul56K (hx 1) (siMem_mul56K
            ha2 ha2))) (siMem_mul56K (hx 2) (siMem_mul56K ha3 ha3)))
          (siMem_mul56K (siMem_mul56K ha1 ha2) ha3))
        (by ring)
    · intro i; rw [hp1_f i (boxMidV2 b)]
      fin_cases i
      · exact siMem_zero_ext
      · exact siMem_eq_ext (siMem_dblK (siMem_mul56K (hb.c_mem 1) (hd1M (hx 1) (hx 2) (hx 3)))) (by
        simp only; ring)
      · exact siMem_eq_ext (siMem_dblK (siMem_mul56K (hb.c_mem 2) (hd2M (hx 1) (hx 2) (hx 3)))) (by
        simp only; ring)
      · exact siMem_eq_ext (siMem_dblK (siMem_mul56K (hb.c_mem 3) (hd3M (hx 1) (hx 2) (hx 3)))) (by
        simp only; ring)
      · exact siMem_zero_ext
      · exact siMem_zero_ext
    · intro i j ξ hξ
      have s := hasFDerivAt_sq6; have c := hasFDerivAt_coord6
      unfold partial2; rw [show (fun y => partial1 i fD y) = _ from funext (hp1_f i)]
      fin_cases i
      all_goals dsimp only
      · simp only [fderiv_const_apply, Pi.zero_apply]; fin_cases j <;> exact siMem_zero_ext
      · have hd := (((c 1 ξ).const_mul 2).mul ((((((hasFDerivAt_const a0R ξ).sub (s 2 ξ)).mul (s 3
        ξ)).add ((s 2 ξ).const_mul 8)).add ((s 3 ξ).const_mul 4)).sub ((s 1 ξ).const_mul
        8))).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
        have hd_t : HasFDerivAt (fun x : Fin 6 → ℝ => 2 * x 1 * ((a0R - x 2 * x 2) * (x 3 * x 3) + 8
          * (x 2 * x 2) + 4 * (x 3 * x 3) - 8 * (x 1 * x 1))) _ ξ := hd
        have hf_eq : (fun x : Fin 6 → ℝ => match 1 with
          | 1 => 2 * x 1 * ((a0R - x 2 * x 2) * (x 3 * x 3) + 8 * (x 2 * x 2) + 4 * (x 3 * x 3) - 8
            * (x 1 * x 1))
          | 2 => 2 * x 2 * ((a0R - x 1 * x 1) * (x 3 * x 3) + 8 * (x 1 * x 1) + 4 * (x 3 * x 3) - 8
            * (x 2 * x 2))
          | 3 => 2 * x 3 * (a0R * (8 - a0R + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3)) + 4 * (x 1 * x
            1 + x 2 * x 2) - (x 1 * x 1) * (x 2 * x 2) - 16)
          | _ => 0) = fun x : Fin 6 → ℝ => 2 * x 1 * ((a0R - x 2 * x 2) * (x 3 * x 3) + 8 * (x 2 * x
            2) + 4 * (x 3 * x 3) - 8 * (x 1 * x 1)) := rfl
        rw [hf_eq, hd_t.fderiv]
        fin_cases j
        · simp [coord]; exact siMem_zero_ext
        · exact siMem_eq_ext (siMem_subK (siMem_dblK (hd1M (hX 1 ξ hξ) (hX 2 ξ hξ) (hX 3 ξ hξ)))
          (siMem_dblK (siMem_dblK (siMem_dblK (siMem_dblK (siMem_dblK (hX 1 ξ hξ))))))) (by simp
          [coord]; ring)
        · exact siMem_eq_ext (siMem_mul56K (siMem_dblK (siMem_dblK (siMem_mul56K (hY 2 ξ hξ) (hY 1 ξ
          hξ)))) (siMem_subK (siMem_addK eFour_mem eFour_mem) (hX 3 ξ hξ))) (by simp [coord]; ring)
        · exact siMem_eq_ext (siMem_mul56K (siMem_dblK (siMem_dblK (siMem_mul56K (hY 3 ξ hξ) (hY 1 ξ
          hξ)))) (siMem_subK (siMem_addK e3969_625_mem eFour_mem) (hX 2 ξ hξ))) (by simp [coord];
          ring)
        · simp [coord]; exact siMem_zero_ext
        · simp [coord]; exact siMem_zero_ext
      · have hd := (((c 2 ξ).const_mul 2).mul ((((((hasFDerivAt_const a0R ξ).sub (s 1 ξ)).mul (s 3
        ξ)).add ((s 1 ξ).const_mul 8)).add ((s 3 ξ).const_mul 4)).sub ((s 2 ξ).const_mul
        8))).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
        have hf_eq : (fun x : Fin 6 → ℝ => match 2 with
          | 1 => 2 * x 1 * ((a0R - x 2 * x 2) * (x 3 * x 3) + 8 * (x 2 * x 2) + 4 * (x 3 * x 3) - 8
            * (x 1 * x 1))
          | 2 => 2 * x 2 * ((a0R - x 1 * x 1) * (x 3 * x 3) + 8 * (x 1 * x 1) + 4 * (x 3 * x 3) - 8
            * (x 2 * x 2))
          | 3 => 2 * x 3 * (a0R * (8 - a0R + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3)) + 4 * (x 1 * x
            1 + x 2 * x 2) - (x 1 * x 1) * (x 2 * x 2) - 16)
          | _ => 0) = fun x : Fin 6 → ℝ => 2 * x 2 * ((a0R - x 1 * x 1) * (x 3 * x 3) + 8 * (x 1 * x
            1) + 4 * (x 3 * x 3) - 8 * (x 2 * x 2)) := rfl
        rw [hf_eq, hd.fderiv]
        fin_cases j
        · simp [coord]; exact siMem_zero_ext
        · exact siMem_eq_ext (siMem_mul56K (siMem_dblK (siMem_dblK (siMem_mul56K (hY 2 ξ hξ) (hY 1 ξ
          hξ)))) (siMem_subK (siMem_addK eFour_mem eFour_mem) (hX 3 ξ hξ))) (by simp [coord]; ring)
        · exact siMem_eq_ext (siMem_subK (siMem_dblK (hd2M (hX 1 ξ hξ) (hX 2 ξ hξ) (hX 3 ξ hξ)))
          (siMem_dblK (siMem_dblK (siMem_dblK (siMem_dblK (siMem_dblK (hX 2 ξ hξ))))))) (by simp
          [coord]; ring)
        · exact siMem_eq_ext (siMem_mul56K (siMem_dblK (siMem_dblK (siMem_mul56K (hY 3 ξ hξ) (hY 2 ξ
          hξ)))) (siMem_subK (siMem_addK e3969_625_mem eFour_mem) (hX 1 ξ hξ))) (by simp [coord];
          ring)
        · simp [coord]; exact siMem_zero_ext
        · simp [coord]; exact siMem_zero_ext
      · have hd := (((c 3 ξ).const_mul 2).mul ((((((hasFDerivAt_const (8 - a0R) ξ).add (s 1 ξ)).add
        (s 2 ξ)).sub ((s 3 ξ).const_mul 2)).const_mul a0R |>.add (((s 1 ξ).add (s 2 ξ)).const_mul
        4)).sub ((s 1 ξ).mul (s 2 ξ)) |>.sub_const 16)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
        have hf_eq : (fun x : Fin 6 → ℝ => match 3 with
          | 1 => 2 * x 1 * ((a0R - x 2 * x 2) * (x 3 * x 3) + 8 * (x 2 * x 2) + 4 * (x 3 * x 3) - 8
            * (x 1 * x 1))
          | 2 => 2 * x 2 * ((a0R - x 1 * x 1) * (x 3 * x 3) + 8 * (x 1 * x 1) + 4 * (x 3 * x 3) - 8
            * (x 2 * x 2))
          | 3 => 2 * x 3 * (a0R * (8 - a0R + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3)) + 4 * (x 1 * x
            1 + x 2 * x 2) - (x 1 * x 1) * (x 2 * x 2) - 16)
          | _ => 0) = fun x : Fin 6 → ℝ => 2 * x 3 * (a0R * (8 - a0R + x 1 * x 1 + x 2 * x 2 - 2 *
            (x 3 * x 3)) + 4 * (x 1 * x 1 + x 2 * x 2) - (x 1 * x 1) * (x 2 * x 2) - 16) := rfl
        rw [hf_eq, hd.fderiv]
        fin_cases j
        · simp [coord]; exact siMem_zero_ext
        · exact siMem_eq_ext (siMem_mul56K (siMem_dblK (siMem_dblK (siMem_mul56K (hY 3 ξ hξ) (hY 1 ξ
          hξ)))) (siMem_subK (siMem_addK e3969_625_mem eFour_mem) (hX 2 ξ hξ))) (by simp [coord];
          ring)
        · exact siMem_eq_ext (siMem_mul56K (siMem_dblK (siMem_dblK (siMem_mul56K (hY 3 ξ hξ) (hY 2 ξ
          hξ)))) (siMem_subK (siMem_addK e3969_625_mem eFour_mem) (hX 1 ξ hξ))) (by simp [coord];
          ring)
        · exact siMem_eq_ext (siMem_subK (siMem_dblK (hd3M (hX 1 ξ hξ) (hX 2 ξ hξ) (hX 3 ξ hξ)))
          (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K e3969_625_mem (hX 3 ξ hξ)))))) (by simp
          [coord]; ring)
        · simp [coord]; exact siMem_zero_ext
        · simp [coord]; exact siMem_zero_ext
      · simp only [fderiv_const_apply, Pi.zero_apply]; fin_cases j <;> exact siMem_zero_ext
      · simp only [fderiv_const_apply, Pi.zero_apply]; fin_cases j <;> exact siMem_zero_ext
  have htot := aAddConst_encl (aNegL_encl hD) (siMem_packQR56K thresh)
  exact aEncl_of_ev htot (fun _ _ => Eventually.of_forall fun x => by
    unfold fD yOfX Kepler.Assembly.delta234X a0R
    have h2h0 : (((2 : ℝ) * h0) ^ (2 : ℕ)) = 3969 / 625 := by norm_num [h0]
    rw [h2h0]; simp only [V2Sound.qrToQ, qrToQ_def]; ring)

/-! ## 3. Soundness of `evalEulerTaumAJ`, `evalCleanDerivAJ`, `evalDirtyDerivAJ`, `evalD1AlgQuadAJ`
-/

theorem evalEulerTaumAJ_encl (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, boxMemV2 b x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea_pos : ∀ x, boxMemV2 b x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hok : evalEulerTaumAJ aDih c0 cy sig sq (mkSBox56 b) = some R) :
    AEncl b (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) R := by
  unfold evalEulerTaumAJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set box := mkSBox56 b
    have hb : SBoxOk box b := mkSBox56_ok hv
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨iEA, hiEA_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d0, hd0_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d1, hd1_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d2, hd2_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have hD := mkDeltaAJ_encl hv
    obtain ⟨hdel_pos, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hea := mkTwoEulerAAJ_encl hv
    obtain ⟨_, hiEA⟩ := aInvPosL_encl hea hiEA_ok
    have hsEA := aMulExt_encl hsD hiEA
    have hsol := aDblL_encl (aAtanL_encl hsEA)
    have hd0 := evalDihMobiusL_encl 0 (fun x hx => (hpos x hx).1) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 0 hv) hd0_ok
    have hd1 := evalDihMobiusL_encl 1 (fun x hx => (hpos x hx).2.1) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 1 hv) hd1_ok
    have hd2 := evalDihMobiusL_encl 2 (fun x hx => (hpos x hx).2.2) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 2 hv) hd2_ok
    have hwt : ∀ (k : Fin 3) {dk : AJ} {aS : SI} {aR : ℝ}, siMem aS aR →
        AEncl b (fun x => dihYPerm k.val x) dk →
        AEncl b (fun x => dihYPerm k.val x * ((x ⟨k.val, by omega⟩ - 2) * ((25 / 13 : ℝ) * const1) +
          aR))
          (aMulByLin1 dk (aCalcVBPBL box dk).1 (aCalcVBPBL box dk).2 k.val
            (siAddK (siMul56K (siSubK (box.c.get ⟨k.val, by omega⟩) lTwo) lRhoSlope) aS) lRhoSlope
            (siAddK (siMul56K (siSubK (ziInfL (box.c.get ⟨k.val, by omega⟩) (box.w.get ⟨k.val, by
              omega⟩)) lTwo) lRhoSlope) aS)) := by
      intro k dk aS aR ha hdk
      set kf : Fin 6 := ⟨k.val, by omega⟩
      set sR : ℝ := (25 / 13 : ℝ) * const1
      have h := aMulByLin1_encl kf hdk (VA := (aCalcVBPBL box dk).1) (fun i x hx => (aCalcVBPBL_mem
        hdk hx).2 i)
        (c0 := aR - 2 * sR) (c1 := sR)
        (siMem_eq_ext (siMem_addK (siMem_mul56K (siMem_subK (hb.c_mem kf) lTwo_mem) lRhoSlope_mem)
          ha) (by ring))
        lRhoSlope_mem
        (fun x hx => siMem_eq_ext (siMem_addK (siMem_mul56K (siMem_subK (siMem_ziInfL (hb.c_mem kf)
          (sBoxOk_delta_bound hb hx kf)) lTwo_mem) lRhoSlope_mem) ha) (by ring))
      have hfeq : (fun x => dihYPerm k.val x * ((aR - 2 * sR) + sR * x kf)) =
          fun x => dihYPerm k.val x * ((x kf - 2) * sR + aR) := by funext x; ring
      rwa [hfeq] at h
    have hacc := aAddL_encl (aAddL_encl hsol (hwt 0 (siMem_packQR56K aDih) hd0))
      (aAddL_encl (hwt 1 siMem_zero_ext hd1) (hwt 2 siMem_zero_ext hd2))
    set c0R : ℝ := (qrToQ c0 : ℝ) - sol0
    set kR : Fin 6 → ℝ := fun i => (qrToQ (cy i) : ℝ)
    have haff_m := siMem_sum6_lin c0R kR (siMem_subK (siMem_packQR56K c0) lSol0_mem) (fun i =>
      siMem_packQR56K (cy i)) hv
    have haff_cd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => c0R + ∑ i : Fin 6, y i * kR i) x := fun
      x =>
      contDiffAt_const.add (ContDiffAt.sum fun i _ => (contDiff_coord6_lp i).contDiffAt.mul
        contDiffAt_const)
    have haff_p1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR j) x = kR i
      := fun i x => by
      have hf : HasFDerivAt (fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR j) _ x :=
        (hasFDerivAt_const c0R x).add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hasFDerivAt_coord6 j x).mul_const (kR j)))
      unfold partial1; rw [hf.fderiv]
      simp [Fin.sum_univ_six, coord, Pi.single_apply, smul_eq_mul, mul_comm]; fin_cases i <;> simp
    have haff_p2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => c0R + ∑ m : Fin 6, y m * kR m) x = 0
      := fun j i x => by
      unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => kR i from funext (haff_p1 i)];
        simp
    set accF : (Fin 6 → ℝ) → ℝ := fun x =>
      ((Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) +
        Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹)) +
       dihYPerm 0 x * ((x 0 - 2) * ((25 / 13 : ℝ) * const1) + (qrToQ aDih : ℝ))) +
      (dihYPerm 1 x * ((x 1 - 2) * ((25 / 13 : ℝ) * const1) + 0) +
       dihYPerm 2 x * ((x 2 - 2) * ((25 / 13 : ℝ) * const1) + 0))
    let solAJ := aDblL (aAtanL box (aMulExt box sD iEA))
    let accAJ := aAddL (aAddL solAJ (aMulByLin1 d0 (aCalcVBPBL box d0).1 (aCalcVBPBL box d0).2 0
        (siAddK (siMul56K (siSubK box.c.c0 lTwo) lRhoSlope) (siPackQR56K aDih)) lRhoSlope
        (siAddK (siMul56K (siSubK (ziInfL box.c.c0 box.w.w0) lTwo) lRhoSlope) (siPackQR56K aDih))))
      (aAddL (aMulByLin1 d1 (aCalcVBPBL box d1).1 (aCalcVBPBL box d1).2 1
        (siAddK (siMul56K (siSubK box.c.c1 lTwo) lRhoSlope) .zero) lRhoSlope
        (siAddK (siMul56K (siSubK (ziInfL box.c.c1 box.w.w1) lTwo) lRhoSlope) .zero))
       (aMulByLin1 d2 (aCalcVBPBL box d2).1 (aCalcVBPBL box d2).2 2
        (siAddK (siMul56K (siSubK box.c.c2 lTwo) lRhoSlope) .zero) lRhoSlope
        (siAddK (siMul56K (siSubK (ziInfL box.c.c2 box.w.w2) lTwo) lRhoSlope) .zero)))
    have hacc' : AEncl b accF accAJ := hacc
    let c0s := siPackQR56K c0
    let k0 := siPackQR56K (cy 0); let k1 := siPackQR56K (cy 1); let k2 := siPackQR56K (cy 2)
    let k3 := siPackQR56K (cy 3); let k4 := siPackQR56K (cy 4); let k5 := siPackQR56K (cy 5)
    let affV := siAddK (siSubK c0s lSol0)
      (siAddK (siAddK (siAddK (siMul56K box.c.c0 k0) (siMul56K box.c.c1 k1)) (siMul56K box.c.c2 k2))
              (siAddK (siAddK (siMul56K box.c.c3 k3) (siMul56K box.c.c4 k4)) (siMul56K box.c.c5
                k5)))
    have htot : AEncl b (fun x => accF x + (c0R + ∑ i : Fin 6, x i * kR i))
        ⟨siAddK accAJ.v affV,
         ⟨siAddK accAJ.g.g0 k0, siAddK accAJ.g.g1 k1, siAddK accAJ.g.g2 k2,
          siAddK accAJ.g.g3 k3, siAddK accAJ.g.g4 k4, siAddK accAJ.g.g5 k5⟩, accAJ.h⟩ := by
      refine ⟨hv, fun x hx => (hacc'.diff2 x hx).add (haff_cd x), siMem_addK hacc'.v_mem haff_m.1,
        ?_, ?_⟩
      · intro i
        have hp := partial1_add ((hacc'.diff2 _ hacc'.mid_mem).of_le (by norm_num)) ((haff_cd
          _).of_le (by norm_num)) i
        rw [hp, haff_p1]
        fin_cases i
        · exact siMem_addK (hacc'.g_mem 0) (siMem_packQR56K (cy 0))
        · exact siMem_addK (hacc'.g_mem 1) (siMem_packQR56K (cy 1))
        · exact siMem_addK (hacc'.g_mem 2) (siMem_packQR56K (cy 2))
        · exact siMem_addK (hacc'.g_mem 3) (siMem_packQR56K (cy 3))
        · exact siMem_addK (hacc'.g_mem 4) (siMem_packQR56K (cy 4))
        · exact siMem_addK (hacc'.g_mem 5) (siMem_packQR56K (cy 5))
      · intro i j ξ hξ
        have hp := partial2_add (hacc'.diff2 ξ hξ) (haff_cd ξ) j i
        rw [hp, haff_p2, add_zero]; exact hacc'.e_mem i j ξ hξ
    refine aEncl_of_ev htot fun x hx => ?_
    have ho : ∀ᶠ y in 𝓝 x, (0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2) ∧
        0 < upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) ∧
        0 < upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) ∧
        0 < upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4) ∧
        0 < twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) ∧ 0 < deltaXY y := by
      have hc0 := (contDiff_coord6_lp 0).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).1)
      have hc1 := (contDiff_coord6_lp 1).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).2.1)
      have hc2 := (contDiff_coord6_lp 2).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).2.2)
      filter_upwards [hc0, hc1, hc2,
        (show Continuous (fun y : Fin 6 → ℝ => upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5)) by unfold
          upsX; fun_prop).continuousAt.eventually (isOpen_Ioi.mem_nhds (hu1 x hx)),
        (show Continuous (fun y : Fin 6 → ℝ => upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)) by unfold
          upsX; fun_prop).continuousAt.eventually (isOpen_Ioi.mem_nhds (hu2 x hx)),
        (show Continuous (fun y : Fin 6 → ℝ => upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4)) by unfold
          upsX; fun_prop).continuousAt.eventually (isOpen_Ioi.mem_nhds (hu3 x hx)),
        (show Continuous (fun y : Fin 6 → ℝ => twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)) by
          unfold twoEulerAY; fun_prop).continuousAt.eventually (isOpen_Ioi.mem_nhds (hea_pos x hx)),
        (show Continuous deltaXY by unfold deltaXY deltaX; fun_prop).continuousAt.eventually
          (isOpen_Ioi.mem_nhds (hdel_pos x hx))]
        with y a0 a1 a2 b1 b2 b3 bea bd; exact ⟨⟨a0, a1, a2⟩, b1, b2, b3, bea, bd⟩
    filter_upwards [ho] with y ⟨⟨hy0, hy1, hy2⟩, h1u, h2u, h3u, hyEA, hyD⟩
    have ht := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) hy0 hy1
      hy2 h1u h2u h3u hyEA hyD
    have hr : ∀ t : ℝ, rho t = 1 + (t - 2) * ((25 / 13 : ℝ) * const1) := fun t => by rw
      [Kepler.Nli.Kc.rho_eq]; ring
    unfold eulerTaumTarget accF
    simp only [dihYPerm, hr, deltaXY, deltaY] at ht ⊢
    rw [show Real.arctan (Real.sqrt (deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y
      4) (y 5 * y 5)) *
          (twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))⁻¹) +
        Real.arctan (Real.sqrt (deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4)
          (y 5 * y 5)) *
          (twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))⁻¹) =
        2 * Real.arctan (Real.sqrt (deltaX (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y
          4) (y 5 * y 5)) *
          (twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))⁻¹) by ring]
    dsimp only [c0R, kR]; linarith [ht]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

theorem evalCleanDerivAJ_encl (slot : Fin 3) (negate : Bool) (aDih : QR)
    {b : CBox6} {R : AJ} (hv : boxValidB b.lo b.hi = true)
    (hok : evalCleanDerivAJ slot negate aDih (mkSBox56 b) = some R) :
    (∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) ∧
    AEncl b (cleanDerivTarget slot negate (qrToQ aDih : ℝ)) R := by
  unfold evalCleanDerivAJ at hok
  set pb := permCycBox slot (mkSBox56 b)
  set bp := permCBox (cycEquiv slot) b
  have hvp : boxValidB bp.lo bp.hi = true := boxValidB_permCBox (cycEquiv slot) hv
  have hpb_eq : mkSBox56 bp = pb := mkSBox56_permCBox_cyc slot b
  rw [← hpb_eq] at hok
  obtain ⟨xr4, hxr4, hok⟩ := opt_some_lp hok
  obtain ⟨xr5, hxr5, hok⟩ := opt_some_lp hok
  obtain ⟨xr6, hxr6, hok⟩ := opt_some_lp hok
  injection hok with hR; subst hR
  obtain ⟨hp4, he4⟩ := mkXrrAJ_encl hvp 1 2 3 hxr4
  obtain ⟨hp5, he5⟩ := mkXrrAJ_encl hvp 0 2 4 hxr5
  obtain ⟨hp6, he6⟩ := mkXrrAJ_encl hvp 0 1 5 hxr6
  have haS := siMem_packQR56K aDih
  have he1 := mkRhoAJ_encl hvp 0 (aS := if slot.val == 0 then siPackQR56K aDih else .zero) (a := if
    slot.val == 0 then (qrToQ aDih : ℝ) else 0)
    (by cases h : slot.val == 0 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> [exact
      siMem_zero_ext; exact haS])
  have he2 := mkRhoAJ_encl hvp 1 (aS := if slot.val == 2 then siPackQR56K aDih else .zero) (a := if
    slot.val == 2 then (qrToQ aDih : ℝ) else 0)
    (by cases h : slot.val == 2 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> [exact
      siMem_zero_ext; exact haS])
  have he3 := mkRhoAJ_encl hvp 2 (aS := if slot.val == 1 then siPackQR56K aDih else .zero) (a := if
    slot.val == 1 then (qrToQ aDih : ℝ) else 0)
    (by cases h : slot.val == 1 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> [exact
      siMem_zero_ext; exact haS])
  have hraw := aMulKL_encl (aSubL_encl
    (aAddL_encl (aMulExt_encl (aMulExt_encl he4 he4) he1)
      (aMulKL_encl (aMulExt_encl (aSubL_encl he5 he6) (aSubL_encl he2 he3)) eEight_mem))
    (aMulExt_encl he4 (aAddL_encl (aAddL_encl (aMulExt_encl (aConst_encl hvp eSixteen_mem) he1)
      (aMulExt_encl (aSubL_encl he5 (aConst_encl hvp eEight_mem)) he2))
      (aMulExt_encl (aSubL_encl he6 (aConst_encl hvp eEight_mem)) he3))))
    (siMem_negK eFour_mem)
  have hpos_bp : ∀ y, boxMemV2 bp y → 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 :=
    fun y hy => ⟨(hp5 y hy).1, (hp4 y hy).1, (hp4 y hy).2⟩
  have hr : ∀ t : ℝ, rho t = 1 + (t - 2) * ((25 / 13 : ℝ) * const1) := fun t => by rw
    [Kepler.Nli.Kc.rho_eq]; ring
  refine ⟨fun x hx => ?_, ?_⟩
  · have hmem : (fun i => x (cycEquiv slot i)) ∈ {y | boxMemV2 bp y} := by
      intro i; exact hx ((cycEquiv slot) i)
    have hp := hpos_bp _ hmem
    fin_cases slot <;> dsimp [cycEquiv] at hp <;> exact ⟨by tauto, by tauto, by tauto⟩
  · have hxr_sym : ∀ u v w : ℝ, xrr u v w = xrr v u w := fun u v w => by unfold xrr; ring
    cases negate
    · have hunp := aEncl_unpermCyc slot hv hraw
      exact aEncl_of_ev hunp (fun _ _ => Eventually.of_forall fun x => by
        unfold cleanDerivTarget num1; fin_cases slot <;> simp [cycEquiv, hxr_sym, hr] <;> ring)
    · have hunp := aEncl_unpermCyc slot hv (aNegL_encl hraw)
      exact aEncl_of_ev hunp (fun _ _ => Eventually.of_forall fun x => by
        unfold cleanDerivTarget num1; fin_cases slot <;> simp [cycEquiv, hxr_sym, hr] <;> ring)

theorem mkDirtyG123AJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) {d41 g1 g2 g3 : AJ}
    (hok :
      let box := mkSBox56 b
      let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
      let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
      let Y0 := ziInfL y0 box.w.w0; let Y1 := ziInfL y1 box.w.w1; let Y2 := ziInfL y2 box.w.w2
      let Y3 := ziInfL y3 box.w.w3; let Y4 := ziInfL y4 box.w.w4; let Y5 := ziInfL y5 box.w.w5
      let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
      let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
      let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
      let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
      mkDirtyG123AJ box y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 =
        some (d41, g1, g2, g3)) :
    (∀ x, boxMemV2 b x → 0 < x 1 ∧ 0 < x 2 ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧ 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
    AEncl b (fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x
      5)) d41 ∧
    AEncl b (fun x =>
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2;
      let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5;
      -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + deltaX4 x1 x2 x3 x4 x5 x6 * ((x2 + x6 - x1) * (upsX
        x1 x2 x6)⁻¹ + (x3 + x5 - x1) * (upsX x1 x3 x5)⁻¹)) g1 ∧
    AEncl b (fun x =>
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2;
      let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5;
      (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + deltaX4 x2 x3 x1 x5 x6 x4 * ((x2 + x6 - x1) * (upsX x1 x2
        x6)⁻¹))) g2 ∧
    AEncl b (fun x =>
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2;
      let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5;
      (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + deltaX4 x3 x1 x2 x6 x4 x5 * ((x3 + x5 - x1) * (upsX x1 x3
        x5)⁻¹))) g3 := by
  dsimp only at hok; unfold mkDirtyG123AJ at hok
  obtain ⟨inv1, hinv1, hok⟩ := opt_some_lp hok
  obtain ⟨inv2, hinv2, hok⟩ := opt_some_lp hok
  obtain ⟨invY1, hinvY1, hok⟩ := opt_some_lp hok
  obtain ⟨invY2, hinvY2, hok⟩ := opt_some_lp hok
  injection hok with h1; injection h1 with hd41 h2; injection h2 with hg1 h3; injection h3 with hg2
    hg3
  subst hd41; subst hg1; subst hg2; subst hg3
  obtain ⟨hu1, hI1⟩ := aInvPosL_encl (mkUpsAJ_encl hv 0 1 5 (by decide) (by decide) (by decide))
    hinv1
  obtain ⟨hu2, hI2⟩ := aInvPosL_encl (mkUpsAJ_encl hv 0 2 4 (by decide) (by decide) (by decide))
    hinv2
  obtain ⟨hp1, hIY1⟩ := mkInvCoordAJ_encl hv 1 hinvY1
  obtain ⟨hp2, hIY2⟩ := mkInvCoordAJ_encl hv 2 hinvY2
  have hx0 := mkSqCoordAJ_encl hv 0; have hx1 := mkSqCoordAJ_encl hv 1; have hx2 := mkSqCoordAJ_encl
    hv 2
  have hx3 := mkSqCoordAJ_encl hv 3; have hx4 := mkSqCoordAJ_encl hv 4; have hx5 := mkSqCoordAJ_encl
    hv 5
  have hd41 := mkD4SlotAJ_encl 0 hv; have hd42 := mkD4SlotAJ_encl 1 hv; have hd43 := mkD4SlotAJ_encl
    2 hv
  have ht126 := aMulExt_encl (aSubL_encl (aAddL_encl hx1 hx5) hx0) hI1
  have ht135 := aMulExt_encl (aSubL_encl (aAddL_encl hx2 hx4) hx0) hI2
  have hg1e := aAddL_encl (aNegL_encl (aSubL_encl (aSubL_encl (aAddL_encl (aAddL_encl (aAddL_encl
    hx1 hx2) hx4) hx5) (aDblL_encl hx0)) (aDblL_encl hx3)))
    (aMulExt_encl hd41 (aAddL_encl ht126 ht135))
  have hy0 := mkCoordAJ_encl hv 0
  have hg2e := aMulExt_encl (aMulExt_encl hy0 hIY1)
    (aAddL_encl (aNegL_encl (aAddL_encl (aSubL_encl hx1 hx2) hx3)) (aMulExt_encl hd42 ht126))
  have hg3e := aMulExt_encl (aMulExt_encl hy0 hIY2)
    (aAddL_encl (aNegL_encl (aAddL_encl (aSubL_encl hx2 hx1) hx3)) (aMulExt_encl hd43 ht135))
  refine ⟨fun x hx => ⟨hp1 x hx, hp2 x hx, hu1 x hx, hu2 x hx⟩,
    aEncl_of_ev hd41 (fun _ _ => Eventually.of_forall fun _ => rfl),
    aEncl_of_ev hg1e (fun _ _ => Eventually.of_forall fun x => by
      simp only [Fin.val_zero, Nat.reduceAdd]; dsimp only [Kepler.Nli.Engines.OxCompact.dXPartY]
      unfold deltaX4; ring_nf; simp only [mul_add, add_mul, sub_mul, mul_sub]; ring),
    aEncl_of_ev hg2e (fun _ _ => Eventually.of_forall fun x => by
      simp only [Fin.val_one, Nat.reduceAdd]; dsimp only [Kepler.Nli.Engines.OxCompact.dXPartY]
      unfold deltaX4 deltaX5; ring_nf; simp only [mul_add, add_mul, sub_mul, mul_sub]; ring),
    aEncl_of_ev hg3e (fun _ _ => Eventually.of_forall fun x => by
      simp only [Fin.val_two, Nat.reduceAdd]; dsimp only [Kepler.Nli.Engines.OxCompact.dXPartY]
      unfold deltaX4 g4dDX6; ring_nf; simp only [mul_add, add_mul, sub_mul, mul_sub]; ring)⟩

theorem evalDirtyDerivAJ_encl (kDirty : Fin 3) (negate : Bool) (aDih : QR) (sig : Nat) (sq : List
  QR)
    {b : CBox6} {R : AJ} (hv : boxValidB b.lo b.hi = true)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hok : evalDirtyDerivAJ kDirty negate aDih sig sq (mkSBox56 b) = some R) :
    AEncl b (dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ)) R := by
  unfold evalDirtyDerivAJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set bp := permCBox (cycEquiv kDirty) b
    have hvp : boxValidB bp.lo bp.hi = true := boxValidB_permCBox (cycEquiv kDirty) hv
    have hpb_eq : mkSBox56 bp = permCycBox kDirty (mkSBox56 b) := mkSBox56_permCBox_cyc kDirty b
    rw [← hpb_eq] at hok
    obtain ⟨sD, hsD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨invSD, hinvSD_ok, hok⟩ := opt_some_lp hok
    obtain ⟨⟨d41, g1, g2, g3⟩, hg_ok, hok⟩ := opt_some_lp hok
    obtain ⟨d0, hd0_ok, hok⟩ := opt_some_lp hok
    injection hok with hR; subst hR
    have hD := mkDeltaAJ_encl hvp
    obtain ⟨hdel_pos, hsD⟩ := aSqrtL_encl hD hsD_ok
    obtain ⟨_, hinvSD⟩ := aInvPosL_encl hsD hinvSD_ok
    obtain ⟨_, hd41, hg1, hg2, hg3⟩ := mkDirtyG123AJ_encl hvp hg_ok
    have hp0_bp : ∀ y, boxMemV2 bp y → 0 < y 0 := fun y hy => by
      have hm : boxMemV2 b (fun i => y ((cycEquiv kDirty).symm i)) := by
        intro i; have := hy ((cycEquiv kDirty).symm i)
        simpa [bp, permCBox] using this
      have hp := hpos _ hm
      fin_cases kDirty <;> dsimp [cycEquiv] at hp ⊢ <;> tauto
    have hd0 := evalDihMobiusL_encl 0 hp0_bp hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      hd41 (by dsimp only [cycPerm, Fin.val_zero] at *; exact hd0_ok)
    have haS := siMem_packQR56K aDih
    have he1 := mkRhoAJ_encl hvp 0 (aS := if kDirty.val == 0 then siPackQR56K aDih else .zero) (a :=
      if kDirty.val == 0 then (qrToQ aDih : ℝ) else 0)
      (by cases h : kDirty.val == 0 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> [exact
        siMem_zero_ext; exact haS])
    have he2 := mkRhoAJ_encl hvp 1 (aS := if kDirty.val == 2 then siPackQR56K aDih else .zero) (a :=
      if kDirty.val == 2 then (qrToQ aDih : ℝ) else 0)
      (by cases h : kDirty.val == 2 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> [exact
        siMem_zero_ext; exact haS])
    have he3 := mkRhoAJ_encl hvp 2 (aS := if kDirty.val == 1 then siPackQR56K aDih else .zero) (a :=
      if kDirty.val == 1 then (qrToQ aDih : ℝ) else 0)
      (by cases h : kDirty.val == 1 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> [exact
        siMem_zero_ext; exact haS])
    have hraw := aAddL_encl (aMulKL_encl hd0 lRhoSlope_mem)
      (aMulExt_encl (aAddL_encl (aAddL_encl (aMulExt_encl he1 hg1) (aMulExt_encl he2 hg2))
        (aMulExt_encl he3 hg3)) hinvSD)
    have hr : ∀ t : ℝ, rho t = 1 + (t - 2) * ((25 / 13 : ℝ) * const1) := fun t => by rw
      [Kepler.Nli.Kc.rho_eq]; ring
    cases negate
    · have hunp := aEncl_unpermCyc kDirty hv hraw
      refine aEncl_of_ev hunp (fun _ _ => Eventually.of_forall fun x => ?_)
      unfold dirtyDerivTarget dirtyDerivSlot dirtyDerivCore
      fin_cases kDirty <;> simp [cycEquiv, dihYPerm, cycPerm, hr, deltaXY, deltaY]
    · have hunp := aEncl_unpermCyc kDirty hv (aNegL_encl hraw)
      refine aEncl_of_ev hunp (fun _ _ => Eventually.of_forall fun x => ?_)
      unfold dirtyDerivTarget dirtyDerivSlot dirtyDerivCore
      fin_cases kDirty <;> simp [cycEquiv, dihYPerm, cycPerm, hr, deltaXY, deltaY]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

theorem evalD1AlgQuadAJ_encl (aDih c0 c1 c2 cSlope : QR)
    {b : CBox6} {R : AJ} (hv : boxValidB b.lo b.hi = true)
    (hok : evalD1AlgQuadAJ aDih c0 c1 c2 cSlope (mkSBox56 b) = some R) :
    AEncl b (fun x =>
      let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
      let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
      let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
      let d41 := deltaX4 x1 x2 x3 x4 x5 x6
      let d42 := deltaX4 x2 x3 x1 x5 x6 x4
      let d43 := deltaX4 x3 x1 x2 x6 x4 x5
      let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5
        - x1) * u135⁻¹)
      let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
      let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
      ((rho (x 0) + (qrToQ aDih : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
        ((qrToQ c0 : ℝ) + deltaXY x * ((qrToQ c1 : ℝ) - deltaXY x * (qrToQ c2 : ℝ))) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ cSlope : ℝ)) * (x 0 * 2)⁻¹) R := by
  unfold evalD1AlgQuadAJ at hok
  obtain ⟨⟨d41, g1, g2, g3⟩, hg_ok, hok⟩ := opt_some_lp hok
  obtain ⟨invY0, hinvY0, hok⟩ := opt_some_lp hok
  injection hok with hR; subst hR
  obtain ⟨hp12, hd41, hg1, hg2, hg3⟩ := mkDirtyG123AJ_encl hv hg_ok
  obtain ⟨hp0, hIY0⟩ := mkInvCoordAJ_encl hv 0 hinvY0
  have hD := mkDeltaAJ_encl hv
  have he1 := mkRhoAJ_encl hv 0 (siMem_packQR56K aDih)
  have he2 := mkRhoAJ_encl hv 1 siMem_zero_ext
  have he3 := mkRhoAJ_encl hv 2 siMem_zero_ext
  have halg := aAddL_encl (aAddL_encl (aMulExt_encl he1 hg1) (aMulExt_encl he2 hg2)) (aMulExt_encl
    he3 hg3)
  have hquad := aAddConst_encl (aMulExt_encl hD (aAddConst_encl (aMulKL_encl (aNegL_encl hD)
    (siMem_packQR56K c2)) (siMem_packQR56K c1))) (siMem_packQR56K c0)
  have hslope : siMem (siMul56K (siMul56K lRhoSlope (siPackQR56K cSlope)) (siPackQR56K ⟨1, 1⟩))
      (((25 / 13 : ℝ) * const1) * (qrToQ cSlope : ℝ) * (1 / 2)) :=
    siMem_eq_ext (siMem_mul56K (siMem_mul56K lRhoSlope_mem (siMem_packQR56K cSlope))
      (siMem_packQR56K ⟨1, 1⟩))
      (by simp only [V2Sound.qrToQ, qrToQ_def]; push_cast; ring)
  have hterm := aMulExt_encl (aMulKL_encl (aNegL_encl hd41) hslope) hIY0
  have htot := aAddL_encl (aAddL_encl halg hquad) hterm
  refine aEncl_of_ev htot fun x hx => ?_
  have ho : ∀ᶠ y in 𝓝 x, 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 := by
    filter_upwards [(contDiff_coord6_lp 0).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
      (hp0 x hx)),
      (contDiff_coord6_lp 1).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hp12 x hx).1),
      (contDiff_coord6_lp 2).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hp12 x
        hx).2.1)] with y h0 h1 h2
    exact ⟨h0, h1, h2⟩
  filter_upwards [ho] with y ⟨hy0, hy1, hy2⟩
  have hr : ∀ t : ℝ, rho t = 1 + (t - 2) * ((25 / 13 : ℝ) * const1) := fun t => by rw
    [Kepler.Nli.Kc.rho_eq]; ring
  simp only [hr, deltaXY, V2Sound.qrToQ, qrToQ_def]; field_simp [ne_of_gt hy0, ne_of_gt hy1,
    ne_of_gt hy2]; ring

/-! ## 4. Tree Soundness for `checkLpTreeExt` and `checkSimTreeExt` -/

def ExtSpecSound (sp : ExtAnalyticSpec) (root : CBox6) (F : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ tags sqrts cur out, (∀ x, (tBox cur).mem x → (tBox root).mem x) →
    boxValidB cur.lo cur.hi = true → sp.eval tags sqrts (mkSBox56 cur) = some out →
    SActiveEncl (mkSBox56 cur) cur F out

private theorem lift_ext {b : CBox6} {F : (Fin 6 → ℝ) → ℝ} {o : Option AJ} {out : SJet56}
    (ho : Option.map (ajToSJet (mkSBox56 b)) o = some out)
    (h : ∀ R, o = some R → AEncl b F R) : SActiveEncl (mkSBox56 b) b F out := by
  cases ho_eq : o with
  | none => rw [ho_eq] at ho; cases ho
  | some R => rw [ho_eq] at ho; injection ho with hO; subst hO; exact (h R ho_eq).toSActiveEncl

theorem specExt_eulerTaum (aDih c0 : QR) (cy : Fin 6 → QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    ExtSpecSound (.eulerTaum aDih c0 cy) root
      (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) :=
  fun sig sq _ _ hsub hv ho => lift_ext ho fun _ hr =>
    evalEulerTaumAJ_encl aDih c0 cy sig sq hv
      (fun x hx => hpos x (hsub x hx)) (fun x hx => hu1 x (hsub x hx))
      (fun x hx => hu2 x (hsub x hx)) (fun x hx => hu3 x (hsub x hx))
      (fun x hx => hea x (hsub x hx)) hr

theorem evalEulerTaumAJ_delta_pos (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR)
    {b : CBox6} {R : AJ} (hv : boxValidB b.lo b.hi = true)
    (hok : evalEulerTaumAJ aDih c0 cy sig sq (mkSBox56 b) = some R) :
    ∀ x, boxMemV2 b x → 0 < deltaXY x := by
  unfold evalEulerTaumAJ at hok
  match sq with
  | [_, _, _, _] =>
    dsimp only at hok
    obtain ⟨_, hsD_ok, _⟩ := opt_some_lp hok
    exact (aSqrtL_encl (mkDeltaAJ_encl hv) hsD_ok).1
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hok

theorem specExt_eulerTaum_ite (aDih c0 : QR) (cy : Fin 6 → QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    ExtSpecSound (.eulerTaum aDih c0 cy) root
      (fun x => if 0 < deltaXY x then
        eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x else 0) :=
  fun sig sq b _ hsub hv ho => lift_ext ho fun _ hr => by
    have hdel := evalEulerTaumAJ_delta_pos aDih c0 cy sig sq hv hr
    have hA := evalEulerTaumAJ_encl aDih c0 cy sig sq hv
      (fun x hx => hpos x (hsub x hx)) (fun x hx => hu1 x (hsub x hx))
      (fun x hx => hu2 x (hsub x hx)) (fun x hx => hu3 x (hsub x hx))
      (fun x hx => hea x (hsub x hx)) hr
    exact aEncl_of_ev hA fun x hx => by
      have hopen : IsOpen {y : Fin 6 → ℝ | 0 < deltaXY y} :=
        isOpen_lt continuous_const (by unfold deltaXY deltaX; fun_prop)
      filter_upwards [hopen.mem_nhds (hdel x hx)] with y hy
      simp only [show 0 < deltaXY y from hy, ↓reduceIte]

theorem specExt_cleanDeriv (slot : Fin 3) (negate : Bool) (aDih : QR) (root : CBox6) :
    ExtSpecSound (.cleanDeriv slot negate aDih) root
      (cleanDerivTarget slot negate (qrToQ aDih : ℝ)) :=
  fun _ _ _ _ _ hv ho => lift_ext ho fun _ hr => (evalCleanDerivAJ_encl slot negate aDih hv hr).2

theorem specExt_dirtyDeriv (kDirty : Fin 3) (negate : Bool) (aDih : QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) :
    ExtSpecSound (.dirtyDeriv kDirty negate aDih) root
      (dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ)) :=
  fun sig sq _ _ hsub hv ho => lift_ext ho fun _ hr =>
    evalDirtyDerivAJ_encl kDirty negate aDih sig sq hv (fun x hx => hpos x (hsub x hx)) hr

theorem specExt_d1AlgQuad (aDih c0 c1 c2 cSlope : QR) (root : CBox6) :
    ExtSpecSound (.d1AlgQuad aDih c0 c1 c2 cSlope) root
      (fun x =>
        let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
        let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
        let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
        let d41 := deltaX4 x1 x2 x3 x4 x5 x6
        let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let d43 := deltaX4 x3 x1 x2 x6 x4 x5
        let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 +
          x5 - x1) * u135⁻¹)
        let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
        let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
        ((rho (x 0) + (qrToQ aDih : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
          ((qrToQ c0 : ℝ) + deltaXY x * ((qrToQ c1 : ℝ) - deltaXY x * (qrToQ c2 : ℝ))) +
          (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ cSlope : ℝ)) * (x 0 * 2)⁻¹) :=
  fun _ _ _ _ _ hv ho => lift_ext ho fun _ hr => evalD1AlgQuadAJ_encl aDih c0 c1 c2 cSlope hv hr

theorem specExt_d234Lt (thresh : QR) (root : CBox6) :
    ExtSpecSound (.d234Lt thresh) root
      (fun x => (qrToQ thresh : ℝ) -
        yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3) (x
          4) (x 5)) :=
  fun _ _ _ _ _ hv ho => by
    simp only [ExtAnalyticSpec.eval, Option.some.injEq] at ho; subst ho
    exact (evalD234LtAJ_encl thresh hv).toSActiveEncl

theorem specExt_deltaLt (thresh : QR) (root : CBox6) :
    ExtSpecSound (.deltaLt thresh) root (fun x => (qrToQ thresh : ℝ) - deltaXY x) :=
  fun _ _ _ _ _ hv ho => by
    simp only [ExtAnalyticSpec.eval, Option.some.injEq] at ho; subst ho
    exact (evalDeltaLtAJ_encl thresh hv).toSActiveEncl

theorem evalMu0AJ_encl (slot : Fin 3) {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hok : evalMu0AJ slot (mkSBox56 b) = some R) :
    AEncl b (muTarget slot 0) R := by
  unfold evalMu0AJ at hok
  dsimp only at hok
  set bp := permCBox (cycEquiv slot) b
  have hvp : boxValidB bp.lo bp.hi = true := boxValidB_permCBox (cycEquiv slot) hv
  rw [← mkSBox56_permCBox_cyc slot b] at hok
  injection hok with hR; subst hR
  have ⟨hM, hMp, hu, hup, _⟩ := mkMMp0_encl hvp
  have hpack : ∀ (box : SBox56) (M Mp u up : AJ),
      AEncl bp (fun x => mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4)
        (x 5)) M →
      AEncl bp (fun x => mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x
        4) (x 5)) Mp →
      AEncl bp (fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) u →
      AEncl bp (fun x => 2 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) up →
      box = mkSBox56 bp →
      AEncl b (muTarget slot 0) (unpermCycAJ slot (aSubL (aMulExt box M up) (aMulExt box Mp u))) :=
        by
    intro box M Mp u up hM' hMp' hu' hup' hbox; subst hbox
    have hlhs := aSubL_encl (aMulExt_encl hM' hup') (aMulExt_encl hMp' hu')
    have hcore_eq : (fun x : Fin 6 → ℝ =>
        mPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * (2 * (x
          1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
          mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) * upsX
            (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) =
        fun x => muCore 0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext x; unfold muCore upsX; simp only [↓reduceIte]; ring
    have hcongr : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}, f = g → AEncl b f A → AEncl b g A :=
      fun h hA => h ▸ hA
    have hcongrP : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}, f = g → AEncl bp f A → AEncl bp g A :=
      fun h hA => h ▸ hA
    have hu_p := aEncl_unpermCyc slot hv (hcongrP hcore_eq hlhs)
    have hfeq : (fun x => muCore 0 (x (cycEquiv slot 0)) (x (cycEquiv slot 1)) (x (cycEquiv slot 2))
        (x (cycEquiv slot 3)) (x (cycEquiv slot 4)) (x (cycEquiv slot 5))) = muTarget slot 0 := by
      funext x; unfold muTarget; fin_cases slot <;> simp [cycEquiv]
    exact hcongr hfeq hu_p
  generalize mkMMp0 (mkSBox56 bp) = mp at hM hMp hu hup ⊢
  exact hpack (mkSBox56 bp) mp.2.1 mp.2.2.1 mp.2.2.2.1 mp.2.2.2.2.1 hM hMp hu hup rfl

theorem specExt_mu0 (slot : Fin 3) (root : CBox6) :
    ExtSpecSound (.mu0 slot) root (muTarget slot 0) :=
  fun _ _ _ _ _ hv ho => by
    simp only [ExtAnalyticSpec.eval] at ho
    exact lift_ext ho fun _ hr => evalMu0AJ_encl slot hv hr

theorem specExt_base {sp : LpAnalyticSpec} {root : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (h : LpAnalyticSpecSound sp root F) : ExtSpecSound (.base sp) root F := h

private theorem ext_qr_le_R {a b : QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) :=
  qrToQ_le_R h

private theorem ext_qr_lt_R {a b : QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_lt a b).mp h

private theorem ext_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; by_cases h : i = d
  · subst h; cases toHi <;> simp only [boxPinFace, tBox, ↓reduceIte, Bool.false_eq_true,
    Function.update_self]
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
  · simpa [boxPinFace, tBox, h] using hx i

private theorem ext_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (d : Fin 6) (toHi : Bool) : ∀ y, (tBox (boxPinFace b d toHi)).mem y → (tBox b).mem y := by
  intro y hy i; have hyi := hy i
  by_cases h : i = d
  · subst h
    have hle : (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp ((List.all_eq_true.mp hv) i (List.mem_finRange i))
    have hlo_eq : (Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ (b.lo i) : ℝ) = (qrToQ (b.lo i) : ℝ) :=
      rfl
    have hhi_eq : (Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ (b.hi i) : ℝ) = (qrToQ (b.hi i) : ℝ) :=
      rfl
    cases toHi <;> simp only [boxPinFace, tBox, ↓reduceIte, Bool.false_eq_true] at hyi ⊢ <;> simp
      only [hlo_eq, hhi_eq] at hyi ⊢ <;> constructor <;> linarith
  · simpa [boxPinFace, tBox, h] using hyi

private theorem ext_sym_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d), Function.update x d v p.1 ≤ Function.update x d v p.2
      := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp; rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith [hsym p hp.1]
  · rw [Function.update_of_ne h1]; exact hsym p hp.1

private theorem ext_sym_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d), Function.update x d v p.1 ≤ Function.update x d v p.2
      := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp; rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith [hsym p hp.1]
  · rw [Function.update_of_ne h2]; exact hsym p hp.1

theorem checkLeafExt_sound {sp : ExtAnalyticSpec} {root cur : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hspec : ExtSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (leaf : LpTreeL2Plus) (hchk : checkLeafExt sp cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLeafExt at hchk
    cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
    rw [hv] at hchk; dsimp only at hchk
    cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some
      out =>
    rw [ho] at hchk; exact sSlackOk56_pos (mkSBox56_ok hv) (hspec tags sqrts cur out hsub hv ho)
      hchk
  | quad tags sqrts =>
    unfold checkLeafExt at hchk
    cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
    rw [hv] at hchk; dsimp only at hchk
    cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some
      out =>
    rw [ho] at hchk; exact sCheckQuadCert56_pos hv (hspec tags sqrts cur out hsub hv ho) hchk
  | dualChol tags sqrts lam =>
    unfold checkLeafExt at hchk
    cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
    rw [hv] at hchk; dsimp only at hchk
    cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some
      out =>
    rw [ho] at hchk; exact sCheckDualChol56_pos hv (hspec tags sqrts cur out hsub hv ho) lam hchk
  | _ => unfold checkLeafExt at hchk; cases hchk

private theorem ext_memSymPair_sound (sp : List (Fin 6 × Fin 6)) (a b : Fin 6)
    (h : memSymPair sp a b = true) : (a, b) ∈ sp := by
  unfold memSymPair at h
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases p with ⟨pa, pb⟩; dsimp only at heq
  rcases heq with ⟨rfl, rfl⟩; exact hp

private theorem checkMonoStepExt_sound {sp : ExtAnalyticSpec} {root cur : CBox6} {F : (Fin 6 → ℝ) →
  ℝ}
    (hspec : ExtSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    {dim : Fin 6} {toHi : Bool} {tags : Nat} {sqrts : List QR}
    (hchk : checkMonoStepExt sp cur dim toHi tags sqrts = true) :
    boxValidB cur.lo cur.hi = true ∧
    ∀ x, (tBox cur).mem x →
      F (Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) :
        ℝ))) ≤ F x := by
  unfold checkMonoStepExt at hchk
  cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
  rw [hv] at hchk; dsimp only at hchk
  cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some out
    =>
  rw [ho] at hchk
  have hAE := hspec tags sqrts cur out hsub hv ho
  exact ⟨rfl, fun x hx => sCheckMonoDir56_sound hv hAE dim toHi hchk x hx⟩

private theorem checkConcaveStepExt_sound {sp : ExtAnalyticSpec} {root cur : CBox6} {F : (Fin 6 → ℝ)
  → ℝ}
    (hspec : ExtSpecSound sp root F) (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    {dim : Fin 6} {tags : Nat} {sqrts : List QR}
    (hchk : checkConcaveStepExt sp cur dim tags sqrts = true) :
    boxValidB cur.lo cur.hi = true ∧
    ∀ x, (tBox cur).mem x →
      F (Function.update x dim (qrToQ (cur.lo dim) : ℝ)) ≤ F x ∨
      F (Function.update x dim (qrToQ (cur.hi dim) : ℝ)) ≤ F x := by
  unfold checkConcaveStepExt at hchk
  cases hv : boxValidB cur.lo cur.hi with | false => rw [hv] at hchk; cases hchk | true =>
  rw [hv] at hchk; dsimp only at hchk
  cases ho : sp.eval tags sqrts (mkSBox56 cur) with | none => rw [ho] at hchk; cases hchk | some out
    =>
  rw [ho] at hchk
  have hAE := hspec tags sqrts cur out hsub hv ho
  exact ⟨rfl, fun x hx => min_le_iff.mp (sCheckConcave56_sound hAE dim hchk x hx)⟩

private theorem checkSimMonoAllExt_sound {root cur : CBox6}
    {dim : Fin 6} {toHi : Bool} :
    ∀ (specs : List ExtAnalyticSpec) (Fs : List ((Fin 6 → ℝ) → ℝ)) (tags : List Nat) (sqrts : List
      (List QR)),
      specs.length = Fs.length →
      (∀ (idx : Nat) (sp : ExtAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ), specs[idx]? = some sp → Fs[idx]?
        = some F → ExtSpecSound sp root F) →
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      specs ≠ [] →
      checkSimMonoAllExt specs tags sqrts cur dim toHi = true →
      boxValidB cur.lo cur.hi = true ∧
      ∀ F ∈ Fs, ∀ x, (tBox cur).mem x →
        F (Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) :
          ℝ))) ≤ F x
  | [], _, _, _, _, _, _, hne, _ => absurd rfl hne
  | sp :: sps, F :: Fs, t :: ts, sq :: sqs, hlen, hspec, hsub, _, hchk => by
    simp only [checkSimMonoAllExt, Bool.and_eq_true] at hchk
    have ⟨hv, hhead⟩ := checkMonoStepExt_sound (hspec 0 sp F rfl rfl) hsub hchk.1
    cases sps with
    | nil =>
      cases Fs with
      | nil =>
        refine ⟨hv, fun G hG x hx => ?_⟩
        simp only [List.mem_singleton] at hG; subst hG; exact hhead x hx
      | cons _ _ => simp at hlen
    | cons _ _ =>
      cases Fs with
      | nil => simp at hlen
      | cons _ _ =>
        have ⟨_, htail⟩ := checkSimMonoAllExt_sound (_ :: _) (_ :: _) ts sqs (by simp at hlen ⊢;
          exact hlen)
          (fun idx s g hs hg => hspec (idx + 1) s g hs hg) hsub (List.cons_ne_nil _ _) hchk.2
        refine ⟨hv, fun G hG x hx => ?_⟩
        cases List.mem_cons.mp hG with
        | inl heq => subst heq; exact hhead x hx
        | inr hm => exact htail G hm x hx
  | _ :: _, [], _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, hchk => by simp [checkSimMonoAllExt] at hchk
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, hchk => by simp [checkSimMonoAllExt] at hchk

private theorem checkSimTreeExt_sound_aux
    (specs : List ExtAnalyticSpec) (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard) (root : CBox6)
    (hne_sp : specs ≠ [])
    (hlen : specs.length = Fs.length)
    (hspec : ∀ (idx : Nat) sp F, specs[idx]? = some sp → Fs[idx]? = some F → ExtSpecSound sp root F)
      :
    ∀ (tree : SimTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkSimTreeExt specs guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) sp, specs[idx]? = some sp → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx sp hsp
    have hlt : idx < specs.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsp; cases hsp
    have hltF : idx < Fs.length := by omega
    exact ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro _ cur hsub hchk x hx _ _
    unfold checkSimTreeExt at hchk
    cases h0 : specs[0]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup 0 sp h0
    exact ⟨F, hFm, checkLeafExt_sound (hspec 0 sp F h0 hF0) hsub (.k2t tags sqrts) hchk x hx⟩
  | quad tags sqrts =>
    intro _ cur hsub hchk x hx _ _
    unfold checkSimTreeExt at hchk
    cases h0 : specs[0]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup 0 sp h0
    exact ⟨F, hFm, checkLeafExt_sound (hspec 0 sp F h0 hF0) hsub (.quad tags sqrts) hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro _ cur hsub hchk x hx _ _
    unfold checkSimTreeExt at hchk
    cases h0 : specs[0]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup 0 sp h0
    exact ⟨F, hFm, checkLeafExt_sound (hspec 0 sp F h0 hF0) hsub (.dualChol tags sqrts lam) hchk x
      hx⟩
  | disj dagIdx leaf =>
    intro _ cur hsub hchk x hx _ _
    unfold checkSimTreeExt at hchk
    cases h0 : specs[dagIdx]? with | none => rw [h0] at hchk; cases hchk | some sp =>
    rw [h0] at hchk; obtain ⟨F, hF0, hFm⟩ := hlookup dagIdx sp h0
    exact ⟨F, hFm, checkLeafExt_sound (hspec dagIdx sp F h0 hF0) hsub leaf hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro sp cur hsub hchk x hx hsym hg
    simp only [checkSimTreeExt, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    have hloR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by exact_mod_cast (qrVal_le _ _).mp
      hlo
    have hhiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp
      hhi
    by_cases hxc : x dim ≤ (qrToQ cut : ℝ)
    · exact ihl sp (boxSplitLeft cur dim cut)
        (fun y hy => hsub y (fun k => by
          have hyk := hy k; by_cases e : k = dim
          · subst e; dsimp only [boxSplitLeft, tBox] at hyk ⊢; simp only [↓reduceIte] at hyk; exact
            ⟨hyk.1, le_trans hyk.2 hhiR⟩
          · dsimp only [boxSplitLeft, tBox] at hyk ⊢; simp only [e, ↓reduceIte] at hyk; exact hyk))
        hl x (fun i => by
          have hi := hx i; by_cases e : i = dim
          · subst e; dsimp only [boxSplitLeft, tBox]; simp only [↓reduceIte]; exact ⟨hi.1, hxc⟩
          · dsimp only [boxSplitLeft, tBox]; simp only [e, ↓reduceIte]; exact hi) hsym hg
    · exact ihr sp (boxSplitRight cur dim cut)
        (fun y hy => hsub y (fun k => by
          have hyk := hy k; by_cases e : k = dim
          · subst e; dsimp only [boxSplitRight, tBox] at hyk ⊢; simp only [↓reduceIte] at hyk; exact
            ⟨le_trans hloR hyk.1, hyk.2⟩
          · dsimp only [boxSplitRight, tBox] at hyk ⊢; simp only [e, ↓reduceIte] at hyk; exact hyk))
        hr x (fun i => by
          have hi := hx i; by_cases e : i = dim
          · subst e; dsimp only [boxSplitRight, tBox]; simp only [↓reduceIte]; exact ⟨le_of_not_ge
            hxc, hi.2⟩
          · dsimp only [boxSplitRight, tBox]; simp only [e, ↓reduceIte]; exact hi) hsym hg
  | monoPin dim toHi tags sqrts ch ih =>
    intro sp cur hsub hchk x hx hsym hg
    unfold checkSimTreeExt at hchk
    cases specs with
    | nil => cases hchk
    | cons s0 srest =>
      cases srest with
      | cons _ _ => cases hchk
      | nil =>
        cases Fs with
        | nil => simp at hlen
        | cons F0 frest =>
          cases frest with
          | cons _ _ => simp at hlen
          | nil =>
            dsimp only at hchk
            by_cases hst : (guardMonoSafeB guard cur dim toHi && checkMonoStepExt s0 cur dim toHi
              tags sqrts) = true
            · rw [ite_eq_left hst] at hchk
              rw [Bool.and_eq_true] at hst
              obtain ⟨hv, hmono⟩ := checkMonoStepExt_sound (hspec 0 s0 F0 rfl rfl) hsub hst.2
              let v : ℝ := if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ)
              let x' := Function.update x dim v
              have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := ext_boxPinFace_mem hx dim toHi
              have hsym' : ∀ p ∈ sp.filter (fun p => if toHi then p.1 != dim else p.2 != dim), x'
                p.1 ≤ x' p.2 := by
                cases toHi
                · exact ext_sym_lo hsym dim (hx dim).1
                · exact ext_sym_hi hsym dim (hx dim).2
              have hg' : guardActive guard x' := by
                have := guardMonoSafeB_sound guard cur dim toHi x hx hg hst.1
                exact this
              obtain ⟨G, hGm, hGp⟩ := ih _ (boxPinFace cur dim toHi) (fun y hy => hsub y
                (ext_boxPinFace_sub hv dim toHi y hy)) hchk x' hx' hsym' hg'
              simp only [List.mem_singleton] at hGm; subst hGm
              exact ⟨G, List.mem_singleton_self G, lt_of_lt_of_le hGp (hmono x hx)⟩
            · rw [ite_eq_right hst] at hchk; cases hchk
  | simMonoPin dim toHi tags sqrts ch ih =>
    intro sp cur hsub hchk x hx hsym hg
    unfold checkSimTreeExt at hchk
    by_cases hst : (guardMonoSafeB guard cur dim toHi && checkSimMonoAllExt specs tags sqrts cur dim
      toHi) = true
    · rw [ite_eq_left hst] at hchk
      rw [Bool.and_eq_true] at hst
      obtain ⟨hv, hmono⟩ := checkSimMonoAllExt_sound specs Fs tags sqrts hlen hspec hsub hne_sp
        hst.2
      let v : ℝ := if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ)
      let x' := Function.update x dim v
      have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := ext_boxPinFace_mem hx dim toHi
      have hsym' : ∀ p ∈ sp.filter (fun p => if toHi then p.1 != dim else p.2 != dim), x' p.1 ≤ x'
        p.2 := by
        cases toHi
        · exact ext_sym_lo hsym dim (hx dim).1
        · exact ext_sym_hi hsym dim (hx dim).2
      have hg' : guardActive guard x' := guardMonoSafeB_sound guard cur dim toHi x hx hg hst.1
      obtain ⟨G, hGm, hGp⟩ := ih _ (boxPinFace cur dim toHi) (fun y hy => hsub y (ext_boxPinFace_sub
        hv dim toHi y hy)) hchk x' hx' hsym' hg'
      exact ⟨G, hGm, lt_of_lt_of_le hGp (hmono G hGm x hx)⟩
    · rw [ite_eq_right hst] at hchk; cases hchk
  | concaveSplit dim tags sqrts loCh hiCh ihlo ihhi =>
    intro sp cur hsub hchk x hx hsym hg
    unfold checkSimTreeExt at hchk
    cases specs with
    | nil => cases hchk
    | cons s0 srest =>
      cases srest with
      | cons _ _ => cases hchk
      | nil =>
        cases Fs with
        | nil => simp at hlen
        | cons F0 frest =>
          cases frest with
          | cons _ _ => simp at hlen
          | nil =>
            dsimp only at hchk
            by_cases hst : (guardConcSafeB guard cur dim && checkConcaveStepExt s0 cur dim tags
              sqrts) = true
            · rw [ite_eq_left hst, Bool.and_eq_true] at hchk
              rw [Bool.and_eq_true] at hst
              obtain ⟨hv, hconc⟩ := checkConcaveStepExt_sound (hspec 0 s0 F0 rfl rfl) hsub hst.2
              have hgLo := guardConcSafeB_sound guard cur dim false x hx hg hst.1
              have hgHi := guardConcSafeB_sound guard cur dim true x hx hg hst.1
              rcases hconc x hx with hle | hle
              · obtain ⟨G, hGm, hGp⟩ := ihlo _ (boxPinFace cur dim false) (fun y hy => hsub y
                (ext_boxPinFace_sub hv dim false y hy)) hchk.1
                  _ (ext_boxPinFace_mem hx dim false) (ext_sym_lo hsym dim (hx dim).1) hgLo
                simp only [List.mem_singleton] at hGm; subst hGm
                exact ⟨G, List.mem_singleton_self G, lt_of_lt_of_le hGp hle⟩
              · obtain ⟨G, hGm, hGp⟩ := ihhi _ (boxPinFace cur dim true) (fun y hy => hsub y
                (ext_boxPinFace_sub hv dim true y hy)) hchk.2
                  _ (ext_boxPinFace_mem hx dim true) (ext_sym_hi hsym dim (hx dim).2) hgHi
                simp only [List.mem_singleton] at hGm; subst hGm
                exact ⟨G, List.mem_singleton_self G, lt_of_lt_of_le hGp hle⟩
            · rw [ite_eq_right hst] at hchk; cases hchk
  | symPrune a b =>
    intro sp cur _ hchk x hx hsym _
    simp only [checkSimTreeExt, Bool.and_eq_true] at hchk
    exact absurd (lt_of_le_of_lt (hsym (a, b) (ext_memSymPair_sound sp a b hchk.1))
      (lt_of_le_of_lt (hx b).2 (lt_of_lt_of_le (ext_qr_lt_R hchk.2) (hx a).1))) (lt_irrefl _)
  | guardPrune =>
    intro _ cur _ hchk x hx _ hg
    unfold checkSimTreeExt at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hg; linarith

theorem checkSimTreeExt_sound
    (specs : List ExtAnalyticSpec) (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard) (root : CBox6)
    (hne_sp : specs ≠ [])
    (hlen : specs.length = Fs.length)
    (hspec : ∀ (idx : Nat) sp F, specs[idx]? = some sp → Fs[idx]? = some F → ExtSpecSound sp root F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : SimTreeL2Plus)
    (hchk : checkSimTreeExt specs guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      ∃ F ∈ Fs, 0 < F x :=
  checkSimTreeExt_sound_aux specs Fs guard root hne_sp hlen hspec tree symPairs root (fun _ h => h)
    hchk

theorem checkSimTreeExt_1_sound (sp : ExtAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ)
    (guard : Option LpGuard) (root : CBox6) (hspec : ExtSpecSound sp root F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : SimTreeL2Plus)
    (hchk : checkSimTreeExt [sp] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x := by
  intro x hx hsym hg
  obtain ⟨G, hGm, hGp⟩ := checkSimTreeExt_sound [sp] [F] guard root (List.cons_ne_nil _ _) rfl
    (fun idx s g hs hg' => by match idx with | 0 => cases hs; cases hg'; exact hspec | _ + 1 =>
      cases hs)
    symPairs tree hchk x hx hsym hg
  simp only [List.mem_singleton] at hGm; rwa [hGm] at hGp

theorem checkSimTreeExt_2_sound (sp0 sp1 : ExtAnalyticSpec) (F0 F1 : (Fin 6 → ℝ) → ℝ)
    (guard : Option LpGuard) (root : CBox6)
    (h0 : ExtSpecSound sp0 root F0) (h1 : ExtSpecSound sp1 root F1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : SimTreeL2Plus)
    (hchk : checkSimTreeExt [sp0, sp1] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < F0 x ∨ 0 < F1 x := by
  intro x hx hsym hg
  obtain ⟨G, hGm, hGp⟩ := checkSimTreeExt_sound [sp0, sp1] [F0, F1] guard root (List.cons_ne_nil _
    _) rfl
    (fun idx s g hs hg' => by match idx with | 0 => cases hs; cases hg'; exact h0 | 1 => cases hs;
      cases hg'; exact h1 | _ + 2 => cases hs)
    symPairs tree hchk x hx hsym hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hGm
  rcases hGm with rfl | rfl <;> [exact Or.inl hGp; exact Or.inr hGp]

private def lpToSim : LpTreeL2Plus → SimTreeL2Plus
  | .k2t t s => .k2t t s
  | .quad t s => .quad t s
  | .dualChol t s l => .dualChol t s l
  | .disj d l => .disj d l
  | .bisect d c l r => .bisect d c (lpToSim l) (lpToSim r)
  | .monoPin d h t s c => .monoPin d h t s (lpToSim c)
  | .concaveSplit d t s l r => .concaveSplit d t s (lpToSim l) (lpToSim r)
  | .symPrune a b => .symPrune a b
  | .guardPrune => .guardPrune

private theorem checkLpTreeExt_eq_sim (specs : List ExtAnalyticSpec) (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6) (tree : LpTreeL2Plus) :
    checkLpTreeExt specs guard symPairs cur tree = checkSimTreeExt specs guard symPairs cur (lpToSim
      tree) := by
  induction tree generalizing specs symPairs cur with
  | k2t _ _ | quad _ _ | dualChol _ _ _ | disj _ _ | symPrune _ _ | guardPrune => rfl
  | bisect d c l r ihl ihr => simp [checkLpTreeExt, checkSimTreeExt, lpToSim, ihl, ihr]
  | monoPin d h t s ch ih =>
    unfold checkLpTreeExt checkSimTreeExt lpToSim
    cases specs with
    | nil => rfl
    | cons s0 srest =>
      cases srest with
      | cons _ _ => rfl
      | nil => dsimp only; by_cases hcond : (guardMonoSafeB guard cur d h && checkMonoStepExt s0 cur
        d h t s) = true <;> simp only [hcond, ↓reduceIte] <;> [exact ih _ _ _; rfl]
  | concaveSplit d t s l r ihl ihr =>
    unfold checkLpTreeExt checkSimTreeExt lpToSim
    cases specs with
    | nil => rfl
    | cons s0 srest =>
      cases srest with
      | cons _ _ => rfl
      | nil => dsimp only; split_ifs <;> [simp [ihl, ihr]; rfl]

theorem checkLpTreeExt_1_sound (sp : ExtAnalyticSpec) (F : (Fin 6 → ℝ) → ℝ)
    (guard : Option LpGuard) (root : CBox6) (hspec : ExtSpecSound sp root F)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeExt [sp] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x :=
  checkSimTreeExt_1_sound sp F guard root hspec symPairs (lpToSim tree) (by rwa [←
    checkLpTreeExt_eq_sim])

theorem checkLpTreeExt_2_sound (sp0 sp1 : ExtAnalyticSpec) (F0 F1 : (Fin 6 → ℝ) → ℝ)
    (guard : Option LpGuard) (root : CBox6)
    (h0 : ExtSpecSound sp0 root F0) (h1 : ExtSpecSound sp1 root F1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeExt [sp0, sp1] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < F0 x ∨ 0 < F1 x :=
  checkSimTreeExt_2_sound sp0 sp1 F0 F1 guard root h0 h1 symPairs (lpToSim tree) (by rwa [←
    checkLpTreeExt_eq_sim])

end Kepler.Nli.Tier1Diet.AnalyticExt
