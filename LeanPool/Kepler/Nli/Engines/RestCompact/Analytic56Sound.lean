/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56MulSound
public import LeanPool.Kepler.Nli.Engines.RestCompact.RestBridge

/-!
# Analytic56Sound

Kepler.Nli.Engines.RestCompact.Analytic56Sound — Complete Mathlib Soundness for `Analytic56Core`.

Proves (True Standard Three, 0 `sorryAx`, 0 `native_decide`):
1. `evalDihMobius_encl`: Möbius-cancelled dihedral jet matches `dihYPerm k x` (`sm = 0, 1, 2`).
2. `mulDxBy2Term_encl`, `mkOppTermAJ_encl`: exact 2-var polynomial multipliers.
3. `evalRestDerivAJ_encl` → `restDerivTarget axis cfg x` (all 6 axes, all `RestFormulaCfg`).
4. `evalRestGamma4AJ_encl` → `restGamma4Target cfg x`.
5. `evalRestGamma4BallAJ_encl` & `evalRestDerivBallAJ_encl` → ball-augmented targets.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight
  tBox qrToQ qrToQ_def qrVal_le gchi0R gchi1R deltaXY dXPartY dihYPerm cOxIdx1 cOxIdx2 cOxIdx3
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators


private theorem val3_s : (3 : Fin 6).val = 3 := rfl
private theorem val4_s : (4 : Fin 6).val = 4 := rfl
private theorem val5_s : (5 : Fin 6).val = 5 := rfl
private theorem fmod0 (h : 0 % 6 < 6) : (⟨0 % 6, h⟩ : Fin 6) = 0 := rfl
private theorem fmod1 (h : 1 % 6 < 6) : (⟨1 % 6, h⟩ : Fin 6) = 1 := rfl
private theorem fmod2 (h : 2 % 6 < 6) : (⟨2 % 6, h⟩ : Fin 6) = 2 := rfl
private theorem fmod3 (h : 3 % 6 < 6) : (⟨3 % 6, h⟩ : Fin 6) = 3 := rfl
private theorem fmod4 (h : 4 % 6 < 6) : (⟨4 % 6, h⟩ : Fin 6) = 4 := rfl
private theorem fmod5 (h : 5 % 6 < 6) : (⟨5 % 6, h⟩ : Fin 6) = 5 := rfl
private theorem fin6_s (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i
  <;> simp
private theorem opt_some_s {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : Option.rec none f o = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩
private theorem qrToQ_cast_r (q : OxI.QR) : (OxCompact.qrToQ q : ℝ) = (q.n : ℝ) / ((q.d + 1 : Nat) :
  ℝ) := by
  rw [OxCompact.qrToQ_def]; push_cast; rfl

/-! ## 1. Möbius-Cancelled Dihedral Soundness (`evalDihMobius_encl`) -/

abbrev aEncl_const_add := @AnalyticBase56.aEncl_const_add
private abbrev aEncl_of_ev := @AnalyticBase56.aEncl_of_ev

theorem evalDihMobius_encl {b : CBox6} (k : Fin 6)
    (hpos : ∀ x, boxMemV2 b x → 0 < x k)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    {sD dxOpp : AJ} {sD_vb : SI} {sD_pb : FG} {sm : Nat} {R : AJ}
    (hsD : AEncl b (fun x => Real.sqrt (deltaXY x)) sD)
    (hsD_vb : ∀ x, boxMemV2 b x → siMem sD_vb (Real.sqrt (deltaXY x)))
    (hsD_pb : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet sD_pb i) (partial1 i (fun y => Real.sqrt
      (deltaXY y)) x))
    (hdx : AEncl b (dXPartY (match k.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ =>
      2)) dxOpp)
    (hres : evalDihMobius (mkSBox56 b) k.val ((mkSBox56 b).c.get k)
      (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) sD sD_vb sD_pb dxOpp sm = some R) :
    AEncl b (fun x => dihYPerm k.val x) R := by
  set box := mkSBox56 b
  have h2sD := aDbl_encl hsD
  have hden0 : AEncl b (fun x => (Real.sqrt (deltaXY x) + Real.sqrt (deltaXY x)) * x k)
      (mulByYk k.val (ziInfA (box.c.get k) (box.w.get k)) (box.c.get k)
        (aDbl sD) (siDblK sD_vb) (fgDbl sD_pb)) := by
    refine mulByYk_encl k h2sD (fun x hx => siMem_dblK (hsD_vb x hx)) (fun x hx i => ?_)
    rw [partial1_add ((hsD.diff2 x hx).of_le (by norm_num)) ((hsD.diff2 x hx).of_le (by norm_num))
      i]
    rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_dblK (hsD_pb x hx 0)
    · exact siMem_dblK (hsD_pb x hx 1)
    · exact siMem_dblK (hsD_pb x hx 2)
    · exact siMem_dblK (hsD_pb x hx 3)
    · exact siMem_dblK (hsD_pb x hx 4)
    · exact siMem_dblK (hsD_pb x hx 5)
  exact AnalyticBase56.evalDihMobiusFromDen_dihYPerm_encl k hpos hdel hden0 hdx hres

/-! ## 2. Exact 2-Var `diffC * y_k` Soundness (`mulDxBy2Term_encl`, `mkOppTermAJ_encl`) -/

noncomputable def diffCFun (cfg : RestFormulaCfg) (axis k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k

private theorem diffC_core_encl (cfg : RestFormulaCfg) (axis k : Fin 6) {b : CBox6}
    (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let gQ := siPackQR56K cfg.gQ; let cB := siPackQR56K cfg.cB
    let ya := box.c.get axis; let yk := box.c.get k
    let Ya := ziInfA ya (box.w.get axis); let Yk := ziInfA yk (box.w.get k)
    let g0q := siMul56K aGchi0 gQ; let g1q := siMul56K aGchi1 gQ
    let (v0, gk0, ga0, hka0, pk0, pa0) :=
      ite ((cfg.lmMask k && cfg.lmMask axis) = true) (siMul56K g0q (siSubK yk ya), g0q, siNegK g0q,
        .zero, g0q, siNegK g0q)
        (ite ((!cfg.lmMask k && !cfg.lmMask axis) = true)
          (let c4q := siMul56K a4Mm1Pi gQ
           (siMul56K c4q (siSubK yk ya), c4q, siNegK c4q, .zero, c4q, siNegK c4q))
          (ite ((!cfg.lmMask k && cfg.lmMask axis) = true)
            (let dk := siSubK yk aC63_25; let dK := siSubK Yk aC63_25
             (siAddK (siMul56K g0q (siSubK yk ya)) (siMul56K (siMul56K g1q ya) dk),
              siAddK g0q (siMul56K g1q ya), siAddK (siNegK g0q) (siMul56K g1q dk), g1q,
              siAddK g0q (siMul56K g1q Ya), siAddK (siNegK g0q) (siMul56K g1q dK)))
            (let da := siSubK aC63_25 ya; let dA := siSubK aC63_25 Ya
             (siAddK (siMul56K g0q (siSubK yk ya)) (siMul56K (siMul56K g1q yk) da),
              siAddK g0q (siMul56K g1q da), siSubK (siNegK g0q) (siMul56K g1q yk), siNegK g1q,
              siAddK g0q (siMul56K g1q dA), siSubK (siNegK g0q) (siMul56K g1q Yk)))))
    let (v1, gk1, ga1, pk1, pa1) :=
      ite ((k.val == 0 && cfg.cB.n != 0) = true) (siAddK v0 (siMul56K cB ya), gk0, siAddK ga0 cB,
        pk0, siAddK pa0 cB) (v0, gk0, ga0, pk0, pa0)
    let (v2, gk2, ga2, pk2, pa2) :=
      ite ((axis.val == 0 && cfg.cB.n != 0) = true) (siSubK v1 (siMul56K cB yk), siSubK gk1 cB, ga1,
        siSubK pk1 cB, pa1) (v1, gk1, ga1, pk1, pa1)
    ∃ (c0 cK cA cKA : ℝ),
      (∀ x, diffCFun cfg axis k x = c0 + cK * x k + cA * x axis + cKA * x k * x axis) ∧
      siMem v2 (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b
        axis) ∧
      siMem gk2 (cK + cKA * boxMidV2 b axis) ∧
      siMem ga2 (cA + cKA * boxMidV2 b k) ∧
      siMem hka0 cKA ∧
      (∀ x, boxMemV2 b x → siMem pk2 (cK + cKA * x axis)) ∧
      (∀ x, boxMemV2 b x → siMem pa2 (cA + cKA * x k)) := by
  dsimp only
  have hb := mkSBox56_ok hv
  have hgQ := siMem_packQR56K cfg.gQ
  have hcB := siMem_packQR56K cfg.cB
  have hg0 := siMem_mul56K aGchi0_mem hgQ
  have hg1 := siMem_mul56K aGchi1_mem hgQ
  have hc4 := siMem_mul56K a4Mm1Pi_mem hgQ
  have hYa : ∀ x, boxMemV2 b x → siMem (ziInfA ((mkSBox56 b).c.get axis) ((mkSBox56 b).w.get axis))
    (x axis) :=
    fun x hx => siMem_ziInfA (hb.c_mem axis) (sBoxOk_delta_bound hb hx axis)
  have hYk : ∀ x, boxMemV2 b x → siMem (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) (x k)
    :=
    fun x hx => siMem_ziInfA (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  have hgchi_rel : gchi0R + (63 / 25 : ℝ) * gchi1R = 4 * mm1 / Real.pi := by unfold gchi0R gchi1R;
    ring
  have hcB_zero : cfg.cB.n = 0 → (OxCompact.qrToQ cfg.cB : ℝ) = 0 := fun h => by rw [qrToQ_cast_r];
    simp [h]
  set gR : ℝ := (OxCompact.qrToQ cfg.gQ : ℝ)
  set cBR : ℝ := (OxCompact.qrToQ cfg.cB : ℝ)
  set dkB : ℝ := if k = 0 then cBR else 0
  set daB : ℝ := if axis = 0 then cBR else 0
  have hcb_wrap : ∀ {v0 gk0 ga0 pk0 pa0 hka0 : SI} {c0 cK cA cKA : ℝ},
      (∀ x, diffCFun cfg axis k x = (c0 + cK * x k + cA * x axis + cKA * x k * x axis) + dkB * x
        axis - daB * x k) →
      siMem v0 (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b
        axis) →
      siMem gk0 (cK + cKA * boxMidV2 b axis) →
      siMem ga0 (cA + cKA * boxMidV2 b k) →
      siMem hka0 cKA →
      (∀ x, boxMemV2 b x → siMem pk0 (cK + cKA * x axis)) →
      (∀ x, boxMemV2 b x → siMem pa0 (cA + cKA * x k)) →
      let (v1, gk1, ga1, pk1, pa1) :=
        ite ((k.val == 0 && cfg.cB.n != 0) = true) (siAddK v0 (siMul56K (siPackQR56K cfg.cB)
          ((mkSBox56 b).c.get axis)), gk0, siAddK ga0 (siPackQR56K cfg.cB), pk0, siAddK pa0
          (siPackQR56K cfg.cB))
          (v0, gk0, ga0, pk0, pa0)
      let (v2, gk2, ga2, pk2, pa2) :=
        ite ((axis.val == 0 && cfg.cB.n != 0) = true) (siSubK v1 (siMul56K (siPackQR56K cfg.cB)
          ((mkSBox56 b).c.get k)), siSubK gk1 (siPackQR56K cfg.cB), ga1, siSubK pk1 (siPackQR56K
          cfg.cB), pa1)
          (v1, gk1, ga1, pk1, pa1)
      ∃ (d0 dK dA dKA : ℝ),
        (∀ x, diffCFun cfg axis k x = d0 + dK * x k + dA * x axis + dKA * x k * x axis) ∧
        siMem v2 (d0 + dK * boxMidV2 b k + dA * boxMidV2 b axis + dKA * boxMidV2 b k * boxMidV2 b
          axis) ∧
        siMem gk2 (dK + dKA * boxMidV2 b axis) ∧ siMem ga2 (dA + dKA * boxMidV2 b k) ∧ siMem hka0
          dKA ∧
        (∀ x, boxMemV2 b x → siMem pk2 (dK + dKA * x axis)) ∧
        (∀ x, boxMemV2 b x → siMem pa2 (dA + dKA * x k)) := by
    intro v0 gk0 ga0 pk0 pa0 hka0 c0 cK cA cKA hf hv0 hgk0 hga0 hhka0 hpk0 hpa0
    refine ⟨c0, cK - daB, cA + dkB, cKA, fun x => by rw [hf x]; ring, ?_, ?_, ?_, hhka0, ?_, ?_⟩
    · cases hbk : (k.val == 0 && cfg.cB.n != 0) <;> cases hba : (axis.val == 0 && cfg.cB.n != 0) <;>
        dsimp only [dkB, daB] at *
      all_goals
        have hk' : (if k = 0 then cBR else 0) = if k.val == 0 && cfg.cB.n != 0 then cBR else 0 := by
          by_cases h0 : k = 0
          · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
          · simp [h0, beq_false_of_ne (fun he => h0 (Fin.ext he))]
        have ha' : (if axis = 0 then cBR else 0) = if axis.val == 0 && cfg.cB.n != 0 then cBR else 0
          := by
          by_cases h0 : axis = 0
          · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
          · simp [h0, beq_false_of_ne (fun he => h0 (Fin.ext he))]
        rw [hk', ha', hbk, hba]
        simp only [Bool.false_eq_true, ↓reduceIte]
        first
          | (convert hv0 using 1 <;> (try rfl) <;> ring)
          | (convert siMem_addK hv0 (siMem_mul56K hcB (hb.c_mem axis)) using 1 <;> (try rfl) <;>
            ring)
          | (convert siMem_subK hv0 (siMem_mul56K hcB (hb.c_mem k)) using 1 <;> (try rfl) <;> ring)
          | (convert siMem_subK (siMem_addK hv0 (siMem_mul56K hcB (hb.c_mem axis))) (siMem_mul56K
            hcB (hb.c_mem k)) using 1 <;> (try rfl) <;> ring)
    · have ha' : (if axis = 0 then cBR else 0) = if axis.val == 0 && cfg.cB.n != 0 then cBR else 0
      := by
        by_cases h0 : axis = 0
        · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
        · simp [h0, beq_false_of_ne (fun he => h0 (Fin.ext he))]
      cases hbk : (k.val == 0 && cfg.cB.n != 0) <;> cases hba : (axis.val == 0 && cfg.cB.n != 0) <;>
        (dsimp only [daB]; rw [ha', hba]; simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        first | (convert hgk0 using 1 <;> (try rfl) <;> ring) | (convert siMem_subK hgk0 hcB using 1
          <;> (try rfl) <;> ring)
    · have hk' : (if k = 0 then cBR else 0) = if k.val == 0 && cfg.cB.n != 0 then cBR else 0 := by
        by_cases h0 : k = 0
        · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
        · simp [h0, beq_false_of_ne (fun he => h0 (Fin.ext he))]
      cases hbk : (k.val == 0 && cfg.cB.n != 0) <;> cases hba : (axis.val == 0 && cfg.cB.n != 0) <;>
        (dsimp only [dkB]; rw [hk', hbk]; simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        first | (convert hga0 using 1 <;> (try rfl) <;> ring) | (convert siMem_addK hga0 hcB using 1
          <;> (try rfl) <;> ring)
    · intro x hx
      have ha' : (if axis = 0 then cBR else 0) = if axis.val == 0 && cfg.cB.n != 0 then cBR else 0
        := by
        by_cases h0 : axis = 0
        · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
        · simp [h0, beq_false_of_ne (fun he => h0 (Fin.ext he))]
      cases hbk : (k.val == 0 && cfg.cB.n != 0) <;> cases hba : (axis.val == 0 && cfg.cB.n != 0) <;>
        (dsimp only [daB]; rw [ha', hba]; simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        first | (convert hpk0 x hx using 1 <;> (try rfl) <;> ring) | (convert siMem_subK (hpk0 x hx)
          hcB using 1 <;> (try rfl) <;> ring)
    · intro x hx
      have hk' : (if k = 0 then cBR else 0) = if k.val == 0 && cfg.cB.n != 0 then cBR else 0 := by
        by_cases h0 : k = 0
        · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
        · simp [h0, beq_false_of_ne (fun he => h0 (Fin.ext he))]
      cases hbk : (k.val == 0 && cfg.cB.n != 0) <;> cases hba : (axis.val == 0 && cfg.cB.n != 0) <;>
        (dsimp only [dkB]; rw [hk', hbk]; simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        first | (convert hpa0 x hx using 1 <;> (try rfl) <;> ring) | (convert siMem_addK (hpa0 x hx)
          hcB using 1 <;> (try rfl) <;> ring)
  cases hlk : cfg.lmMask k <;> cases hla : cfg.lmMask axis <;>
    simp only [hlk, hla, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
  · refine hcb_wrap (c0 := 0) (cK := 4 * mm1 / Real.pi * gR) (cA := -(4 * mm1 / Real.pi * gR)) (cKA
    := 0)
      (fun x => by unfold diffCFun restDerivCoef; simp only [hlk, hla, Bool.false_eq_true,
        ↓reduceIte, dkB, daB, gR, cBR]; split_ifs <;> ring)
      (by convert siMem_mul56K hc4 (siMem_subK (hb.c_mem k) (hb.c_mem axis)) using 1; ring)
      (by convert hc4 using 1; ring) (by convert siMem_negK hc4 using 1; ring) siMem_zero
      (fun _ _ => by convert hc4 using 1; ring) (fun _ _ => by convert siMem_negK hc4 using 1; ring)
  · refine hcb_wrap (c0 := 0) (cK := gchi0R * gR) (cA := -(gchi0R * gR + (63 / 25 : ℝ) * (gchi1R *
    gR))) (cKA := gchi1R * gR)
      (fun x => by unfold diffCFun restDerivCoef; simp only [hlk, hla, Bool.false_eq_true,
        ↓reduceIte, dkB, daB, gR, cBR]; rw [← hgchi_rel]; split_ifs <;> ring)
      (by convert siMem_addK (siMem_mul56K hg0 (siMem_subK (hb.c_mem k) (hb.c_mem axis)))
        (siMem_mul56K (siMem_mul56K hg1 (hb.c_mem axis)) (siMem_subK (hb.c_mem k) aC63_25_mem))
        using 1; ring)
      (by convert siMem_addK hg0 (siMem_mul56K hg1 (hb.c_mem axis)) using 1)
      (by convert siMem_addK (siMem_negK hg0) (siMem_mul56K hg1 (siMem_subK (hb.c_mem k)
        aC63_25_mem)) using 1; ring)
      hg1
      (fun x hx => by convert siMem_addK hg0 (siMem_mul56K hg1 (hYa x hx)) using 1)
      (fun x hx => by convert siMem_addK (siMem_negK hg0) (siMem_mul56K hg1 (siMem_subK (hYk x hx)
        aC63_25_mem)) using 1; ring)
  · refine hcb_wrap (c0 := 0) (cK := gchi0R * gR + (63 / 25 : ℝ) * (gchi1R * gR)) (cA := -(gchi0R *
    gR)) (cKA := -(gchi1R * gR))
      (fun x => by unfold diffCFun restDerivCoef; simp only [hlk, hla, Bool.false_eq_true,
        ↓reduceIte, dkB, daB, gR, cBR]; rw [← hgchi_rel]; split_ifs <;> ring)
      (by convert siMem_addK (siMem_mul56K hg0 (siMem_subK (hb.c_mem k) (hb.c_mem axis)))
        (siMem_mul56K (siMem_mul56K hg1 (hb.c_mem k)) (siMem_subK aC63_25_mem (hb.c_mem axis)))
        using 1; ring)
      (by convert siMem_addK hg0 (siMem_mul56K hg1 (siMem_subK aC63_25_mem (hb.c_mem axis))) using
        1; ring)
      (by convert siMem_subK (siMem_negK hg0) (siMem_mul56K hg1 (hb.c_mem k)) using 1; ring)
      (siMem_negK hg1)
      (fun x hx => by convert siMem_addK hg0 (siMem_mul56K hg1 (siMem_subK aC63_25_mem (hYa x hx)))
        using 1; ring)
      (fun x hx => by convert siMem_subK (siMem_negK hg0) (siMem_mul56K hg1 (hYk x hx)) using 1;
        ring)
  · refine hcb_wrap (c0 := 0) (cK := gchi0R * gR) (cA := -(gchi0R * gR)) (cKA := 0)
      (fun x => by unfold diffCFun restDerivCoef; simp only [hlk, hla, ↓reduceIte, dkB, daB, gR,
        cBR]; split_ifs <;> ring)
      (by convert siMem_mul56K hg0 (siMem_subK (hb.c_mem k) (hb.c_mem axis)) using 1; ring)
      (by convert hg0 using 1; ring) (by convert siMem_negK hg0 using 1; ring) siMem_zero
      (fun _ _ => by convert hg0 using 1; ring) (fun _ _ => by convert siMem_negK hg0 using 1; ring)

private theorem yk_diffC_derivs (axis k : Fin 6) (hak : axis ≠ k) (c0 cK cA cKA : ℝ) :
    let g : (Fin 6 → ℝ) → ℝ := fun x => (c0 + cK * x k + cA * x axis + cKA * x k * x axis) * x k
    ContDiff ℝ 2 g ∧
    (∀ x j, partial1 j g x =
      if j = k then (cK + cKA * x axis) * x k + (c0 + cK * x k + cA * x axis + cKA * x k * x axis)
      else if j = axis then (cA + cKA * x k) * x k else 0) ∧
    (∀ x i j, partial2 j i g x =
      if i = k then
        if j = k then 2 * (cK + cKA * x axis)
        else if j = axis then cKA * x k + (cA + cKA * x k) else 0
      else if i = axis then
        if j = k then cKA * x k + (cA + cKA * x k) else 0
      else 0) := by
  dsimp only
  have hC2 : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => (c0 + cK * x k + cA * x axis + cKA * x k * x axis) *
    x k) := by
    have := contDiff_coord6 k; have := contDiff_coord6 axis; fun_prop
  have hp1 : ∀ x j, partial1 j (fun y : Fin 6 → ℝ => (c0 + cK * y k + cA * y axis + cKA * y k * y
    axis) * y k) x =
      if j = k then (cK + cKA * x axis) * x k + (c0 + cK * x k + cA * x axis + cKA * x k * x axis)
      else if j = axis then (cA + cKA * x k) * x k else 0 := fun x j => by
    apply partial1_eq_of_hd (hC2.contDiffAt.of_le (by norm_num)) j
    have hyk := hd_upd_y x j k; have hya := hd_upd_y x j axis
    have hd := ((((hasDerivAt_const (x j) c0).add (hyk.const_mul cK)).add (hya.const_mul cA)).add
      ((hyk.const_mul cKA).mul hya)).mul hyk
    refine hd.congr_deriv ?_
    by_cases hjk : j = k
    · subst hjk; simp [hak]
    · by_cases hja : j = axis
      · subst hja; simp [hjk, Ne.symm hjk]
      · simp [hjk, hja, Ne.symm hjk, Ne.symm hja]
  refine ⟨hC2, hp1, fun x i j => ?_⟩
  unfold partial2; rw [show (fun y => partial1 i _ y) = _ from funext fun y => hp1 y i]
  by_cases hik : i = k
  · subst i; simp only [↓reduceIte]
    apply partial1_eq_of_hd (by have := contDiff_coord6 k; have := contDiff_coord6 axis; fun_prop) j
    have hyk := hd_upd_y x j k; have hya := hd_upd_y x j axis
    have hd := (((hasDerivAt_const (x j) cK).add (hya.const_mul cKA)).mul hyk).add
      ((((hasDerivAt_const (x j) c0).add (hyk.const_mul cK)).add (hya.const_mul cA)).add
        ((hyk.const_mul cKA).mul hya))
    refine hd.congr_deriv ?_
    by_cases hjk : j = k
    · subst hjk; simp [hak]; ring
    · by_cases hja : j = axis
      · subst hja; simp [hjk, Ne.symm hjk]
      · simp [hjk, hja, Ne.symm hjk, Ne.symm hja]
  · by_cases hia : i = axis
    · subst i; simp only [hik, ↓reduceIte]
      apply partial1_eq_of_hd (by have := contDiff_coord6 k; have := contDiff_coord6 axis; fun_prop)
        j
      have hyk := hd_upd_y x j k
      have hd := ((hasDerivAt_const (x j) cA).add (hyk.const_mul cKA)).mul hyk
      refine hd.congr_deriv ?_
      by_cases hjk : j = k
      · subst hjk; simp [hak]
      · simp [hjk, Ne.symm hjk]
    · simp only [hik, hia, ↓reduceIte, partial1]; simp

theorem mulDxBy2Term_encl {b : CBox6} (cfg : RestFormulaCfg) (axis k : Fin 6) (hno : axis.val % 3 ≠
  k.val % 3)
    {f : (Fin 6 → ℝ) → ℝ} {dx : AJ} {dvb : SI} {dpb : FG}
    (hdx : AEncl b f dx)
    (hdvb : ∀ x, boxMemV2 b x → siMem dvb (f x))
    (hdpb : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet dpb i) (partial1 i f x)) :
    AEncl b (fun x => f x * (diffCFun cfg axis k x * x k))
      (mulDxBy2Term (mkSBox56 b) cfg axis k
        ((mkSBox56 b).c.get axis) (ziInfA ((mkSBox56 b).c.get axis) ((mkSBox56 b).w.get axis))
          ((mkSBox56 b).w.get axis)
        ((mkSBox56 b).c.get k) (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) ((mkSBox56
          b).w.get k)
        (siPackQR56K cfg.gQ) (siPackQR56K cfg.cB) dx dvb dpb) := by
  set box := mkSBox56 b
  have hb := mkSBox56_ok hdx.valid
  have hδ : ∀ x, boxMemV2 b x → ∀ i : Fin 6, |x i - boxMidV2 b i| ≤ ((mkSBox56 b).w.get i : ℝ) /
    (pSNat56 : ℝ) := fun x hx => sBoxOk_delta_bound hb hx
  have hYa : ∀ x, boxMemV2 b x → siMem (ziInfA (box.c.get axis) (box.w.get axis)) (x axis) :=
    fun x hx => siMem_ziInfA (hb.c_mem axis) (hδ x hx axis)
  have hYk : ∀ x, boxMemV2 b x → siMem (ziInfA (box.c.get k) (box.w.get k)) (x k) :=
    fun x hx => siMem_ziInfA (hb.c_mem k) (hδ x hx k)
  obtain ⟨c0, cK, cA, cKA, hdiff_eq, hdV0, hdgK0, hdgA0, hdhKA0, hdpK0, hdpA0⟩ := diffC_core_encl
    cfg axis k hdx.valid
  obtain ⟨hgC2, hgp1, hgp2⟩ := yk_diffC_derivs axis k (fun h => hno (by rw [h])) c0 cK cA cKA
  have hgeq : (fun x => f x * (diffCFun cfg axis k x * x k)) = (fun x => f x * ((c0 + cK * x k + cA
    * x axis + cKA * x k * x axis) * x k)) :=
    funext fun x => by rw [hdiff_eq x]
  rw [hgeq]
  have hpS := pSNat56_pos_R
  have h2_bd : ∀ {u d1 d2 : ℝ} {U D1 D2 : SI}, siMem U u → siMem D1 d1 → siMem D2 d2 →
      ∀ x, boxMemV2 b x →
      |d1 * (x k - boxMidV2 b k) + d2 * (x axis - boxMidV2 b axis)| ≤
        ((Nat.add (ztMulA (ziAbsA D1) (box.w.get k)) (ztMulA (ziAbsA D2) (box.w.get axis)) : Nat) :
          ℝ) / (pSNat56 : ℝ) := by
    intro u d1 d2 U D1 D2 _ hD1 hD2 x hx
    have one : ∀ (w : Nat) {D : SI} {d dy : ℝ}, siMem D d → |dy| ≤ (w : ℝ) / (pSNat56 : ℝ) →
        |d * dy| ≤ (ztMulA (ziAbsA D) w : ℝ) / (pSNat56 : ℝ) := fun w {D} {d} {dy} hD hdy => by
      rw [abs_mul, ziAbsA_eq]
      have hm := mul_le_mul (siMem_abs hD) hdy (abs_nonneg _) (by positivity)
      have hg := div_le_div_of_nonneg_right (ztMulA_ge (siAbs D) w) hpS.le
      rw [div_mul_div_comm, ← div_div] at hm
      exact le_trans hm hg
    rw [Nat.add_eq, Nat.cast_add, add_div]
    linarith [abs_add_le (d1 * (x k - boxMidV2 b k)) (d2 * (x axis - boxMidV2 b axis)),
      one (box.w.get k) hD1 (hδ x hx k), one (box.w.get axis) hD2 (hδ x hx axis)]
  have hdep1 : ∀ x, boxMemV2 b x → ∀ m, m ≠ axis → m ≠ k → partial1 m (fun y => (c0 + cK * y k + cA
    * y axis + cKA * y k * y axis) * y k) x = 0 :=
    fun x _ m hma hmk => by rw [hgp1]; simp [hma, hmk]
  have hdep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ axis ∧ i ≠ k) ∨ (j ≠ axis ∧ j ≠ k) →
      partial2 j i (fun y => (c0 + cK * y k + cA * y axis + cKA * y k * y axis) * y k) x = 0 :=
    fun x _ i j h => by rw [hgp2]; rcases h with ⟨ha, hk⟩ | ⟨ha, hk⟩ <;> [simp [ha, hk]; (split_ifs
      <;> simp_all)]
  have hdep1_s : ∀ x, boxMemV2 b x → ∀ m, m ≠ k → m ≠ axis → partial1 m (fun y => (c0 + cK * y k +
    cA * y axis + cKA * y k * y axis) * y k) x = 0 :=
    fun x hx m hmk hma => hdep1 x hx m hma hmk
  have hdep2_s : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ k ∧ i ≠ axis) ∨ (j ≠ k ∧ j ≠ axis) →
      partial2 j i (fun y => (c0 + cK * y k + cA * y axis + cKA * y k * y axis) * y k) x = 0 :=
    fun x hx i j h => hdep2 x hx i j (h.imp (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩))
  have hgo : ∀ {dV dgK dgA dhKA dpK dpA : SI},
      siMem dV (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b
        axis) →
      siMem dgK (cK + cKA * boxMidV2 b axis) →
      siMem dgA (cA + cKA * boxMidV2 b k) →
      siMem dhKA cKA →
      (∀ x, boxMemV2 b x → siMem dpK (cK + cKA * x axis)) →
      (∀ x, boxMemV2 b x → siMem dpA (cA + cKA * x k)) →
      AEncl b (fun x => f x * ((c0 + cK * x k + cA * x axis + cKA * x k * x axis) * x k))
        (let ya := box.c.get axis; let Ya := ziInfA ya (box.w.get axis); let waN := box.w.get axis
         let yk := box.c.get k; let Yk := ziInfA yk (box.w.get k); let wkN := box.w.get k
         let v := siMul56K dV yk
         let gk := siAddK (siMul56K dgK yk) dV
         let ga := siMul56K dgA yk
         let hkk := siDblK dpK
         let hka := siAddK (siMul56K dhKA Yk) dpA
         let haa : SI := .zero
         let pk := siAddK (siMul56K dpK Yk) (ziInfA dV (Nat.add (ztMulA (ziAbsA dpK) wkN) (ztMulA
           (ziAbsA dpA) waN)))
         let pa := siMul56K dpA Yk
         let vb := ziInfA v (Nat.add (ztMulA (ziAbsA pk) wkN) (ztMulA (ziAbsA pa) waN))
         match axis.val, k.val with
         | 0, 1 => mulAJ2_01 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 0, 2 => mulAJ2_02 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 0, 4 => mulAJ2_04 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 0, 5 => mulAJ2_05 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 1, 0 => mulAJ2_01 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 1, 2 => mulAJ2_12 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 1, 3 => mulAJ2_13 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 1, 5 => mulAJ2_15 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 2, 0 => mulAJ2_02 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 2, 1 => mulAJ2_12 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 2, 3 => mulAJ2_23 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 2, 4 => mulAJ2_24 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 3, 1 => mulAJ2_13 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 3, 2 => mulAJ2_23 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 3, 4 => mulAJ2_34 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 3, 5 => mulAJ2_35 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 4, 0 => mulAJ2_04 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 4, 2 => mulAJ2_24 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 4, 3 => mulAJ2_34 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 4, 5 => mulAJ2_45 dx dvb dpb v ga gk vb pa pk haa hka hkk
         | 5, 0 => mulAJ2_05 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 5, 1 => mulAJ2_15 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 5, 3 => mulAJ2_35 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | 5, 4 => mulAJ2_45 dx dvb dpb v gk ga vb pk pa hkk hka haa
         | _, _ => dx) := by
    intro dV dgK dgA dhKA dpK dpA hdV hdgK hdgA hdhKA hdpK hdpA
    have hbv := siMem_mul56K hdV (hb.c_mem k)
    have hbgk := siMem_addK (siMem_mul56K hdgK (hb.c_mem k)) hdV
    have hbga := siMem_mul56K hdgA (hb.c_mem k)
    have hbhkk := fun (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) => (two_mul (cK + cKA * ξ axis)).symm ▸
      siMem_dblK (hdpK ξ hξ)
    have hbhka := fun (ξ : Fin 6 → ℝ) (hξ : boxMemV2 b ξ) =>
      siMem_addK (siMem_mul56K hdhKA (hYk ξ hξ)) (hdpA ξ hξ)
    have hbpk := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) =>
      siMem_addK (siMem_mul56K (hdpK x hx) (hYk x hx)) (siMem_ziInfA hdV (show |(c0 + cK * x k + cA
        * x axis + cKA * x k * x axis) - (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA *
        boxMidV2 b k * boxMidV2 b axis)| ≤ _ from by
        have hlin : (c0 + cK * x k + cA * x axis + cKA * x k * x axis) -
            (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b axis) =
            (cK + cKA * x axis) * (x k - boxMidV2 b k) + (cA + cKA * boxMidV2 b k) * (x axis -
              boxMidV2 b axis) := by ring
        rw [hlin]; exact h2_bd siMem_zero (hdpK x hx) (hdpA _ hdx.mid_mem) x hx))
    have hbpa := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) =>
      siMem_mul56K (hdpA x hx) (hYk x hx)
    have hbvb := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => siMem_ziInfA hbv (by
      have hlin : (c0 + cK * x k + cA * x axis + cKA * x k * x axis) * x k -
          (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b axis) *
            boxMidV2 b k =
          ((cK + cKA * x axis) * x k + (c0 + cK * boxMidV2 b k + cA * x axis + cKA * boxMidV2 b k *
            x axis)) * (x k - boxMidV2 b k) +
          ((cA + cKA * boxMidV2 b k) * boxMidV2 b k) * (x axis - boxMidV2 b axis) := by ring
      rw [hlin]
      have hsub_dv : ∀ {D1 D2 : SI}, siMem D1 (cK + cKA * x axis) → siMem D2 (cA + cKA * boxMidV2 b
        k) →
          |(c0 + cK * boxMidV2 b k + cA * x axis + cKA * boxMidV2 b k * x axis) -
           (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b axis)| ≤
          ((Nat.add (ztMulA (ziAbsA D1) (box.w.get k)) (ztMulA (ziAbsA D2) (box.w.get axis)) : Nat)
            : ℝ) / (pSNat56 : ℝ) := by
        intro D1 D2 _ hD2
        have hsub : (c0 + cK * boxMidV2 b k + cA * x axis + cKA * boxMidV2 b k * x axis) -
            (c0 + cK * boxMidV2 b k + cA * boxMidV2 b axis + cKA * boxMidV2 b k * boxMidV2 b axis) =
            (cA + cKA * boxMidV2 b k) * (x axis - boxMidV2 b axis) := by ring
        rw [hsub, abs_mul]
        have hm := mul_le_mul (siMem_abs hD2) (hδ x hx axis) (abs_nonneg _) (by positivity)
        rw [div_mul_div_comm, ← div_div] at hm
        have hg := div_le_div_of_nonneg_right (ztMulA_ge (siAbs D2) (box.w.get axis)) hpS.le
        rw [ziAbsA_eq D2, Nat.add_eq, Nat.cast_add, add_div]
        linarith [le_trans hm hg, div_nonneg (Nat.cast_nonneg (ztMulA (ziAbsA D1) (box.w.get k)))
          hpS.le]
      have hpk_alt := siMem_addK (siMem_mul56K (hdpK x hx) (hYk x hx)) (siMem_ziInfA hdV (hsub_dv
        (hdpK x hx) (hdpA _ hdx.mid_mem)))
      exact h2_bd siMem_zero hpk_alt (hbpa _ hdx.mid_mem) x hx)
    rcases fin6_s axis with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_s k with rfl | rfl |
      rfl | rfl | rfl | rfl

    · exact absurd rfl hno
    · exact mulAJ2_01_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_02_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact absurd rfl hno
    · exact mulAJ2_04_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_05_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_01_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
    · exact mulAJ2_12_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_13_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact absurd rfl hno
    · exact mulAJ2_15_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_02_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact mulAJ2_12_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
    · exact mulAJ2_23_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_24_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact absurd rfl hno
    · exact absurd rfl hno
    · exact mulAJ2_13_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact mulAJ2_23_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
    · exact mulAJ2_34_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_35_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_04_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
    · exact mulAJ2_24_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact mulAJ2_34_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
    · exact mulAJ2_45_encl hdx (fun x _ => hgC2.contDiffAt) hdep1 hdep2 hdvb hdpb hbv (by rw [hgp1];
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) (by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) hbvb (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun x hx => by rw [hgp1]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero) (fun ξ hξ => by rw [partial2_comm
      hgC2.contDiffAt, hgp2]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ)
      (fun ξ hξ => by rw [hgp2]; simp only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ)
    · exact mulAJ2_05_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact mulAJ2_15_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
    · exact mulAJ2_35_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact mulAJ2_45_encl hdx (fun x _ => hgC2.contDiffAt) hdep1_s hdep2_s hdvb hdpb hbv (by rw
      [hgp1]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbgk) (by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbga) hbvb (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpk x hx) (fun x hx => by rw [hgp1]; simp
      only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact hbpa x hx) (fun ξ hξ => by rw [hgp2]; simp
      only [Fin.isValue, ↓reduceIte]; exact hbhkk ξ hξ) (fun ξ hξ => by rw [hgp2]; simp only
      [Fin.isValue, ↓reduceIte, Fin.reduceEq]; exact hbhka ξ hξ) (fun _ _ => by rw [hgp2]; simp only
      [Fin.isValue, Fin.reduceEq, ↓reduceIte]; exact siMem_zero)
    · exact absurd rfl hno
  unfold mulDxBy2Term
  generalize cfg.lmMask k = b1 at hdV0 hdgK0 hdgA0 hdhKA0 hdpK0 hdpA0 ⊢
  generalize cfg.lmMask axis = b2 at hdV0 hdgK0 hdgA0 hdhKA0 hdpK0 hdpA0 ⊢
  generalize (k.val == 0) = b3 at hdV0 hdgK0 hdgA0 hdhKA0 hdpK0 hdpA0 ⊢
  generalize (axis.val == 0) = b4 at hdV0 hdgK0 hdgA0 hdhKA0 hdpK0 hdpA0 ⊢
  generalize (cfg.cB.n != 0) = b5 at hdV0 hdgK0 hdgA0 hdhKA0 hdpK0 hdpA0 ⊢
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    exact hgo hdV0 hdgK0 hdgA0 hdhKA0 hdpK0 hdpA0

theorem mkOppTermAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (cfg : RestFormulaCfg) (axis opp : Fin 6) (hao : axis ≠ opp) :
    AEncl b (fun x => diffCFun cfg axis opp x * x opp * 2)
      (mkOppTermAJ cfg axis opp
        ((mkSBox56 b).c.get axis) (ziInfA ((mkSBox56 b).c.get axis) ((mkSBox56 b).w.get axis))
        ((mkSBox56 b).c.get opp) (ziInfA ((mkSBox56 b).c.get opp) ((mkSBox56 b).w.get opp))
        (siPackQR56K cfg.gQ) (siPackQR56K cfg.cB)) := by
  have hb := mkSBox56_ok hv
  have hYk : ∀ x, boxMemV2 b x → siMem (ziInfA ((mkSBox56 b).c.get opp) ((mkSBox56 b).w.get opp)) (x
    opp) :=
    fun x hx => siMem_ziInfA (hb.c_mem opp) (sBoxOk_delta_bound hb hx opp)
  obtain ⟨c0, cK, cA, cKA, hdiff_eq, hdV, hdgK, hdgA, hdhKA, hdpK, hdpA⟩ := diffC_core_encl cfg axis
    opp hv
  dsimp only at hdV hdgK hdgA hdhKA hdpK hdpA
  obtain ⟨hgC2, hgp1, hgp2⟩ := yk_diffC_derivs axis opp hao c0 cK cA cKA
  have hgeq : (fun x => diffCFun cfg axis opp x * x opp * 2) =
      (fun x => ((c0 + cK * x opp + cA * x axis + cKA * x opp * x axis) * x opp) +
                ((c0 + cK * x opp + cA * x axis + cKA * x opp * x axis) * x opp)) :=
    funext fun x => by rw [hdiff_eq x]; ring
  rw [hgeq]
  unfold mkOppTermAJ; dsimp only
  let fgMk (gk ga : SI) : FG :=
    ⟨if 0 == opp.val then gk else if 0 == axis.val then ga else .zero,
     if 1 == opp.val then gk else if 1 == axis.val then ga else .zero,
     if 2 == opp.val then gk else if 2 == axis.val then ga else .zero,
     if 3 == opp.val then gk else if 3 == axis.val then ga else .zero,
     if 4 == opp.val then gk else if 4 == axis.val then ga else .zero,
     if 5 == opp.val then gk else if 5 == axis.val then ga else .zero⟩
  have hfg : ∀ (gk ga : SI) (i : Fin 6), fgGet (fgMk gk ga) i = if i = opp then gk else if i = axis
    then ga else .zero := by
    intro gk ga i
    have hval : ∀ (n : Nat) (hn : n < 6),
        (if n == opp.val then gk else if n == axis.val then ga else .zero) =
        (if (⟨n, hn⟩ : Fin 6) = opp then gk else if (⟨n, hn⟩ : Fin 6) = axis then ga else .zero) :=
          fun n hn => by
      simp only [Fin.ext_iff, beq_iff_eq]
    fin_cases i
    · exact hval 0 (by decide)
    · exact hval 1 (by decide)
    · exact hval 2 (by decide)
    · exact hval 3 (by decide)
    · exact hval 4 (by decide)
    · exact hval 5 (by decide)
  let fhMk (hkk hka : SI) : FH :=
    let hSet (i j : Nat) :=
      if i == opp.val && j == opp.val then hkk
      else if (i == opp.val && j == axis.val) || (i == axis.val && j == opp.val) then hka
      else .zero
    ⟨hSet 0 0, hSet 1 0, hSet 1 1, hSet 2 0, hSet 2 1, hSet 2 2, hSet 3 0, hSet 3 1, hSet 3 2, hSet
        3 3,
     hSet 4 0, hSet 4 1, hSet 4 2, hSet 4 3, hSet 4 4, hSet 5 0, hSet 5 1, hSet 5 2, hSet 5 3, hSet
       5 4, hSet 5 5⟩
  have hfh : ∀ (hkk hka : SI) (i j : Fin 6), fhGet (fhMk hkk hka) i j =
      if i = opp ∧ j = opp then hkk
      else if (i = opp ∧ j = axis) ∨ (i = axis ∧ j = opp) then hka
      else .zero := by
    intro hkk hka i j
    have hval : ∀ (m n : Nat) (hm : m < 6) (hn : n < 6),
        (if m == opp.val && n == opp.val then hkk
         else if (m == opp.val && n == axis.val) || (m == axis.val && n == opp.val) then hka
         else .zero) =
        (if (⟨m, hm⟩ : Fin 6) = opp ∧ (⟨n, hn⟩ : Fin 6) = opp then hkk
         else if ((⟨m, hm⟩ : Fin 6) = opp ∧ (⟨n, hn⟩ : Fin 6) = axis) ∨ ((⟨m, hm⟩ : Fin 6) = axis ∧
           (⟨n, hn⟩ : Fin 6) = opp) then hka
         else .zero) := fun m n hm hn => by
      simp only [Fin.ext_iff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have hsym : ∀ (m n : Nat) (hm : m < 6) (hn : n < 6),
        (if n == opp.val && m == opp.val then hkk
         else if (n == opp.val && m == axis.val) || (n == axis.val && m == opp.val) then hka
         else .zero) =
        (if (⟨m, hm⟩ : Fin 6) = opp ∧ (⟨n, hn⟩ : Fin 6) = opp then hkk
         else if ((⟨m, hm⟩ : Fin 6) = opp ∧ (⟨n, hn⟩ : Fin 6) = axis) ∨ ((⟨m, hm⟩ : Fin 6) = axis ∧
           (⟨n, hn⟩ : Fin 6) = opp) then hka
         else .zero) := fun m n hm hn => by
      simp only [Fin.ext_iff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_comm, or_comm]
    fin_cases i <;> fin_cases j <;> first | exact hval _ _ (by decide) (by decide) | exact hsym _ _
      (by decide) (by decide)
  refine ⟨hv, fun x _ => hgC2.contDiffAt.add hgC2.contDiffAt,
    siMem_dblK (siMem_mul56K hdV (hb.c_mem opp)), ?_, ?_⟩
  · intro i; have hm := sBoxOk_mid_mem hb
    rw [partial1_add (hgC2.contDiffAt.of_le (by norm_num)) (hgC2.contDiffAt.of_le (by norm_num)) i,
      hgp1]
    change siMem (fgGet (fgMk _ _) i) _
    rw [hfg]
    by_cases hio : i = opp
    · subst i; simp only [↓reduceIte]; exact siMem_dblK (siMem_addK (siMem_mul56K hdgK (hb.c_mem
      opp)) hdV)
    · by_cases hia : i = axis
      · subst i; simp only [hio, ↓reduceIte]; exact siMem_dblK (siMem_mul56K hdgA (hb.c_mem opp))
      · simp only [hio, hia, ↓reduceIte, add_zero]; exact siMem_zero
  · intro i j ξ hξ
    rw [partial2_add hgC2.contDiffAt hgC2.contDiffAt j i, hgp2]
    change siMem (fhGet (fhMk _ _) i j) _
    rw [hfh]
    have hkk := siMem_dblK (siMem_dblK (hdpK ξ hξ))
    have hka := siMem_dblK (siMem_addK (siMem_mul56K hdhKA (hYk ξ hξ)) (hdpA ξ hξ))
    by_cases hi1 : i = opp <;> by_cases hj1 : j = opp
    · subst i; subst j; simp only [and_self, ↓reduceIte]; convert hkk using 1 <;> (try rfl) <;> ring
    · subst i; by_cases hj2 : j = axis
      · subst j; simp only [hj1, and_false, ↓reduceIte, true_and, true_or]; convert hka using 1 <;>
        (try rfl) <;> ring
      · simp only [hj1, hj2, hao, and_false, false_and, or_self, ↓reduceIte, add_zero]; exact
        siMem_zero
    · subst j; by_cases hi2 : i = axis
      · subst i; simp only [hi1, false_and, ↓reduceIte, and_true, or_true]; convert hka using 1 <;>
        (try rfl) <;> ring
      · simp only [hi1, hi2, hao, and_false, false_and, or_self, ↓reduceIte, add_zero]; exact
        siMem_zero
    · simp only [hi1, hj1, false_and, and_false, or_self, ↓reduceIte, ite_self, add_zero]; exact
      siMem_zero

/-! ## 3. Evaluators Soundness (`evalRestDerivAJ`, `evalRestGamma4AJ`, Ball Variants) -/

private theorem box_shared_mems {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2; let y3 := box.c.c3; let y4 :=
      box.c.c4; let y5 := box.c.c5
    let Y0 := ziInfA y0 box.w.w0; let Y1 := ziInfA y1 box.w.w1; let Y2 := ziInfA y2 box.w.w2
    let Y3 := ziInfA y3 box.w.w3; let Y4 := ziInfA y4 box.w.w4; let Y5 := ziInfA y5 box.w.w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
    let y10 := siDblK (siDblK (siMul56K Y1 Y0))
    let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
    let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1)); let
      y32 := siDblK (siDblK (siMul56K Y3 Y2))
    let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1)); let
      y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
    let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1)); let
      y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3)); let y54
      := siDblK (siDblK (siMul56K Y5 Y4))
    (∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ =>
      y5) (boxMidV2 b i)) ∧
    (∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ =>
      x5) (boxMidV2 b i * boxMidV2 b i)) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 =>
      X3 | 4 => X4 | _ => X5) (ξ i * ξ i)) ∧
    siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2
      + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ
        j) + (ξ i * ξ j + ξ i * ξ j))) := by
  dsimp only
  have hb := mkSBox56_ok hv
  have hy : ∀ i : Fin 6, siMem ((mkSBox56 b).c.get i) (boxMidV2 b i) := hb.c_mem
  have hY : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (ziInfA ((mkSBox56 b).c.get i) ((mkSBox56
    b).w.get i)) (ξ i) :=
    fun ξ hξ i => siMem_ziInfA (hb.c_mem i) (sBoxOk_delta_bound hb hξ i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hy 0
    · exact hy 1
    · exact hy 2
    · exact hy 3
    · exact hy 4
    · exact hy 5
  · intro i; rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hy 0) (hy 0)
    · exact siMem_mul56K (hy 1) (hy 1)
    · exact siMem_mul56K (hy 2) (hy 2)
    · exact siMem_mul56K (hy 3) (hy 3)
    · exact siMem_mul56K (hy 4) (hy 4)
    · exact siMem_mul56K (hy 5) (hy 5)
  · intro ξ hξ i; rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hY ξ hξ 0) (hY ξ hξ 0)
    · exact siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 1)
    · exact siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 2)
    · exact siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 3)
    · exact siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 4)
    · exact siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 5)
  · convert siMem_addK (siMem_addK (siMem_addK (siMem_mul56K (hy 0) (hy 0)) (siMem_mul56K (hy 1) (hy
    1))) (siMem_mul56K (hy 2) (hy 2)))
      (siMem_addK (siMem_addK (siMem_mul56K (hy 3) (hy 3)) (siMem_mul56K (hy 4) (hy 4)))
        (siMem_mul56K (hy 5) (hy 5))) using 1
    · rfl
    · ring
  · intro ξ hξ i j hlt
    rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_s j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hlt (by decide)
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 0)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 0)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 1)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 0)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 1)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 2)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 0)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 1)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 2)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 3)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 0)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 1)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 2)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 3)))
          | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 4)))

theorem evalRestDerivAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (axis : Fin 6) (cfg : RestFormulaCfg) (sm : Nat) (sq : List QR) {R : AJ}
    (hpos : ∀ x, boxMemV2 b x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    (hres : evalRestDerivAJ axis cfg sm sq (mkSBox56 b) = some R) :
    AEncl b (restDerivTarget axis cfg) R := by
  have hb := mkSBox56_ok hv
  obtain ⟨hy, hx, hX, hS, hY⟩ := box_shared_mems hv
  have hdx0 := mkDx0A_encl hv hy hx hX hS hY
  have hdx1 := mkDx1A_encl hv hy hx hX hS hY
  have hdx2 := mkDx2A_encl hv hy hx hX hS hY
  have hdx3 := mkDx3A_encl hv hy hx hX hS hY
  have hdx4 := mkDx4A_encl hv hy hx hX hS hY
  have hdx5 := mkDx5A_encl hv hy hx hX hS hY
  have hg12_mem : siMem (siPackQR56K (cfg.gQ.mul ⟨1, 11⟩)) ((OxCompact.qrToQ cfg.gQ : ℝ) / 12) := by
    have h := siMem_packQR56K (cfg.gQ.mul ⟨1, 11⟩)
    convert h using 1; rw [qrToQ_cast_r, qrToQ_cast_r]; unfold OxI.QR.mul; dsimp only; rw [show
      (cfg.gQ.d + 1) * (11 + 1) - 1 + 1 = (cfg.gQ.d + 1) * 12 by omega]; push_cast; field_simp
  have hmulFace : ∀ (k1 k2 : Nat) {sf : (Fin 6 → ℝ) → ℝ} {sum out : AJ},
      (k1 < 6 ∧ k2 < 6) →
      AEncl b sf sum →
      (let (i0, i1, i2) :=
         if axis.val < k1 then if k1 < k2 then (axis.val, k1, k2) else (axis.val, k2, k1)
         else if k2 < k1 then (k2, k1, axis.val)
         else if axis.val < k2 then (k1, axis.val, k2) else (k1, k2, axis.val)
       (i0, i1, i2) = (0, 1, 5) ∨ (i0, i1, i2) = (0, 2, 4) ∨ (i0, i1, i2) = (1, 2, 3) ∨ (i0, i1, i2)
         = (3, 4, 5)) →
      (let box := mkSBox56 b
       let (svb, spb) := aCalcVBPB box sum
       let (i0, i1, i2) :=
         if axis.val < k1 then if k1 < k2 then (axis.val, k1, k2) else (axis.val, k2, k1)
         else if k2 < k1 then (k2, k1, axis.val)
         else if axis.val < k2 then (k1, axis.val, k2) else (k1, k2, axis.val)
       let gw (j : Nat) := match j with | 0 => box.w.w0 | 1 => box.w.w1 | 2 => box.w.w2 | 3 =>
         box.w.w3 | 4 => box.w.w4 | _ => box.w.w5
       let gy (j : Nat) := match j with | 0 => box.c.c0 | 1 => box.c.c1 | 2 => box.c.c2 | 3 =>
         box.c.c3 | 4 => box.c.c4 | _ => box.c.c5
       let gY (j : Nat) := ziInfA (gy j) (gw j)
       let gx (j : Nat) := siMul56K (gy j) (gy j)
       let gX (j : Nat) := siMul56K (gY j) (gY j)
       (Option.casesOn (invUps3 (gw i0) (gw i1) (gw i2) (gy i0) (gy i1) (gy i2) (gY i0) (gY i1) (gY
         i2)
          (gx i0) (gx i1) (gx i2) (gX i0) (gX i1) (gX i2)) none fun (inv, ivb, p0, p1, p2) =>
        match i0, i1, i2 with
        | 0, 1, 5 => some (mulAJ3_015 sum svb spb inv ivb p0 p1 p2)
        | 0, 2, 4 => some (mulAJ3_024 sum svb spb inv ivb p0 p1 p2)
        | 1, 2, 3 => some (mulAJ3_123 sum svb spb inv ivb p0 p1 p2)
        | _, _, _ => some (mulAJ3_345 sum svb spb inv ivb p0 p1 p2)) = some out) →
      AEncl b (fun x => sf x * (upsX (x axis * x axis) (x (fin6Of k1) * x (fin6Of k1)) (x (fin6Of
        k2) * x (fin6Of k2)))⁻¹) out := by
    intro k1 k2 sf sum out ⟨hk1, hk2⟩ hsum htrip heq
    dsimp only at htrip heq
    have hvp := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hsum hx
    have hidx_eq : ∀ (a b c : Fin 6),
        (if axis.val < k1 then if k1 < k2 then (axis.val, k1, k2) else (axis.val, k2, k1)
         else if k2 < k1 then (k2, k1, axis.val)
         else if axis.val < k2 then (k1, axis.val, k2) else (k1, k2, axis.val)) = (a.val, b.val,
           c.val) →
        (∀ x, upsX (x axis * x axis) (x (fin6Of k1) * x (fin6Of k1)) (x (fin6Of k2) * x (fin6Of k2))
          = ups3Fun a b c x) := by
      intro a b c ht x
      have hset : (axis = a ∧ fin6Of k1 = b ∧ fin6Of k2 = c) ∨ (axis = a ∧ fin6Of k1 = c ∧ fin6Of k2
        = b) ∨
          (axis = b ∧ fin6Of k1 = a ∧ fin6Of k2 = c) ∨ (axis = b ∧ fin6Of k1 = c ∧ fin6Of k2 = a) ∨
          (axis = c ∧ fin6Of k1 = a ∧ fin6Of k2 = b) ∨ (axis = c ∧ fin6Of k1 = b ∧ fin6Of k2 = a) :=
            by
        have hfk1 : (fin6Of k1).val = k1 := by unfold fin6Of; exact Nat.mod_eq_of_lt hk1
        have hfk2 : (fin6Of k2).val = k2 := by unfold fin6Of; exact Nat.mod_eq_of_lt hk2
        by_cases c1 : axis.val < k1
        · rw [ite_eq_left c1] at ht
          by_cases c2 : k1 < k2
          · rw [ite_eq_left c2] at ht; obtain ⟨e0, hr⟩ := Prod.mk.inj ht; obtain ⟨e1, e2⟩ := Prod.mk.inj
            hr
            exact Or.inl ⟨Fin.ext e0, Fin.ext (hfk1.trans e1), Fin.ext (hfk2.trans e2)⟩
          · rw [ite_eq_right c2] at ht; obtain ⟨e0, hr⟩ := Prod.mk.inj ht; obtain ⟨e1, e2⟩ := Prod.mk.inj
            hr
            exact Or.inr (Or.inl ⟨Fin.ext e0, Fin.ext (hfk1.trans e2), Fin.ext (hfk2.trans e1)⟩)
        · rw [ite_eq_right c1] at ht
          by_cases c3 : k2 < k1
          · rw [ite_eq_left c3] at ht; obtain ⟨e0, hr⟩ := Prod.mk.inj ht; obtain ⟨e1, e2⟩ := Prod.mk.inj
            hr
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext e2, Fin.ext (hfk1.trans e1),
              Fin.ext (hfk2.trans e0)⟩))))
          · rw [ite_eq_right c3] at ht
            by_cases c4 : axis.val < k2
            · rw [ite_eq_left c4] at ht; obtain ⟨e0, hr⟩ := Prod.mk.inj ht; obtain ⟨e1, e2⟩ :=
              Prod.mk.inj hr
              exact Or.inr (Or.inr (Or.inl ⟨Fin.ext e1, Fin.ext (hfk1.trans e0), Fin.ext (hfk2.trans
                e2)⟩))
            · rw [ite_eq_right c4] at ht; obtain ⟨e0, hr⟩ := Prod.mk.inj ht; obtain ⟨e1, e2⟩ :=
              Prod.mk.inj hr
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext e2, Fin.ext (hfk1.trans e0),
                Fin.ext (hfk2.trans e1)⟩))))
      unfold ups3Fun upsX
      rcases hset with ⟨ea, e1, e2⟩ | ⟨ea, e1, e2⟩ | ⟨ea, e1, e2⟩ | ⟨ea, e1, e2⟩ | ⟨ea, e1, e2⟩ |
        ⟨ea, e1, e2⟩
      · rw [ea, e1, e2]
      · rw [ea, e1, e2]; ring
      · rw [ea, e1, e2]; ring
      · rw [ea, e1, e2]; ring
      · rw [ea, e1, e2]; ring
      · rw [ea, e1, e2]; ring
    rcases htrip with h0 | h1 | h2 | h3
    · rw [congrArg Prod.fst h0, congrArg (fun p => p.2.1) h0, congrArg (fun p => p.2.2) h0] at heq;
      dsimp only at heq
      obtain ⟨⟨inv, ivb, p0, p1, p2⟩, hinv, heq2⟩ := opt_some_s heq
      have ho := Option.some.inj heq2; subst ho
      obtain ⟨_, hJ, hvb, hp0, hp1, hp2⟩ := invUps3_encl hv 0 1 5 (by decide) (by decide) (by
        decide) hinv
      have hres' := mulAJ3_015_encl hsum hJ (fun x hx => (hvp x hx).1) (fun x hx => (hvp x hx).2)
        hvb hp0 hp1 hp2
      exact (funext fun x => congrArg (fun u => sf x * u⁻¹) (hidx_eq 0 1 5 h0 x).symm) ▸ hres'
    · rw [congrArg Prod.fst h1, congrArg (fun p => p.2.1) h1, congrArg (fun p => p.2.2) h1] at heq;
      dsimp only at heq
      obtain ⟨⟨inv, ivb, p0, p1, p2⟩, hinv, heq2⟩ := opt_some_s heq
      have ho := Option.some.inj heq2; subst ho
      obtain ⟨_, hJ, hvb, hp0, hp1, hp2⟩ := invUps3_encl hv 0 2 4 (by decide) (by decide) (by
        decide) hinv
      have hres' := mulAJ3_024_encl hsum hJ (fun x hx => (hvp x hx).1) (fun x hx => (hvp x hx).2)
        hvb hp0 hp1 hp2
      exact (funext fun x => congrArg (fun u => sf x * u⁻¹) (hidx_eq 0 2 4 h1 x).symm) ▸ hres'
    · rw [congrArg Prod.fst h2, congrArg (fun p => p.2.1) h2, congrArg (fun p => p.2.2) h2] at heq;
      dsimp only at heq
      obtain ⟨⟨inv, ivb, p0, p1, p2⟩, hinv, heq2⟩ := opt_some_s heq
      have ho := Option.some.inj heq2; subst ho
      obtain ⟨_, hJ, hvb, hp0, hp1, hp2⟩ := invUps3_encl hv 1 2 3 (by decide) (by decide) (by
        decide) hinv
      have hres' := mulAJ3_123_encl hsum hJ (fun x hx => (hvp x hx).1) (fun x hx => (hvp x hx).2)
        hvb hp0 hp1 hp2
      exact (funext fun x => congrArg (fun u => sf x * u⁻¹) (hidx_eq 1 2 3 h2 x).symm) ▸ hres'
    · rw [congrArg Prod.fst h3, congrArg (fun p => p.2.1) h3, congrArg (fun p => p.2.2) h3] at heq;
      dsimp only at heq
      obtain ⟨⟨inv, ivb, p0, p1, p2⟩, hinv, heq2⟩ := opt_some_s heq
      have ho := Option.some.inj heq2; subst ho
      obtain ⟨_, hJ, hvb, hp0, hp1, hp2⟩ := invUps3_encl hv 3 4 5 (by decide) (by decide) (by
        decide) hinv
      have hres' := mulAJ3_345_encl hsum hJ (fun x hx => (hvp x hx).1) (fun x hx => (hvp x hx).2)
        hvb hp0 hp1 hp2
      exact (funext fun x => congrArg (fun u => sf x * u⁻¹) (hidx_eq 3 4 5 h3 x).symm) ▸ hres'
  have hcongr : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}, f = g → AEncl b f A → AEncl b g A :=
    fun h hA => h ▸ hA
  have hD_encl := mkDeltaA_encl hv hy hx hX (fun i => by rcases fin6_s i with rfl | rfl | rfl | rfl
    | rfl | rfl <;> first | exact hdx0.v_mem | exact hdx1.v_mem | exact hdx2.v_mem | exact
    hdx3.v_mem | exact hdx4.v_mem | exact hdx5.v_mem) hY
  have hbody : ∀ {alg dxOpp D : AJ},
      AEncl b (fun x =>
        let gR : ℝ := (OxCompact.qrToQ cfg.gQ : ℝ)
        let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
        let fOpp := fin6Of opp; let fA1 := fin6Of a1; let fA2 := fin6Of a2
        let fB1 := fin6Of b1; let fB2 := fin6Of b2
        let diffC (k : Fin 6) : ℝ := restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k
        x axis * dXPartY axis.val x * (gR / 12)
          + diffC fOpp * x fOpp * 2
          - (diffC fA1 * x fA1 * dXPartY da1 x + diffC fA2 * x fA2 * dXPartY da2 x) *
              (upsX (x axis * x axis) (x fA1 * x fA1) (x fA2 * x fA2))⁻¹ * 2
          - (diffC fB1 * x fB1 * dXPartY db1 x + diffC fB2 * x fB2 * dXPartY db2 x) *
              (upsX (x axis * x axis) (x fB1 * x fB1) (x fB2 * x fB2))⁻¹ * 2) alg →
      AEncl b (dXPartY (match axis.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2))
        dxOpp →
      AEncl b deltaXY D →
      (let (s0, s1, s2, s3) := unpackSqrt4 sq
       let box := mkSBox56 b
       let ya := box.c.get axis
       let Ya := ziInfA ya (box.w.get axis)
       let needSqrt := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
       if !needSqrt then some alg
       else
         Option.casesOn (aSqrt box s0 s1 s2 s3 D) none fun sD =>
         let (sD_vb, sD_pb) := aCalcVBPB box sD
         Option.casesOn
           (if !cfg.lmMask axis then some alg
            else
              Option.casesOn (evalDihMobius box axis.val ya Ya sD sD_vb sD_pb dxOpp sm) none fun dih
                =>
              let (dh_vb, dh_pb) := aCalcVBPB box dih
              some (aAdd alg (aMulK (aMulWith sD dih sD_vb sD_pb dh_vb dh_pb) (siMul56K aGchi1
                (siNegK (siPackQR56K cfg.gQ))))))
           none fun acc =>
         if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
           let coef := if axis.val == 0 then siNegK aCBump else aCBump
           let bV := siMul56K (siSubK (siMul56K ya aCHalf) aC63_50) coef
           let bG := siMul56K aCHalf coef
           let bVB := siMul56K (siSubK (siMul56K Ya aCHalf) aC63_50) coef
           let bt := match axis.val with
             | 0 => mulAJ1_0 sD sD_vb sD_pb bV bG bVB bG .zero
             | _ => mulAJ1_3 sD sD_vb sD_pb bV bG bVB bG .zero
           some (aAdd acc bt)
         else some acc) = some R →
      AEncl b (restDerivTarget axis cfg) R := by
    intro alg dxOpp D halg hdxOpp hDE htail
    dsimp only at htail
    by_cases hns : (cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) = false
    · simp only [hns, Bool.not_false, ↓reduceIte] at htail
      have hR := Option.some.inj htail; subst hR
      have hlm : cfg.lmMask axis = false := (Bool.or_eq_false_iff.mp hns).1
      have hbp : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) = false :=
        (Bool.or_eq_false_iff.mp hns).2
      convert halg using 1; funext x; unfold restDerivTarget; simp only [hlm, hbp,
        Bool.false_eq_true, ↓reduceIte, add_zero]
    · have hns_t : (cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) = true :=
      by
        cases h : (cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) <;>
          simp_all
      simp only [hns_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htail
      obtain ⟨sD, hsD_eq, htail⟩ := opt_some_s htail
      obtain ⟨_, hsD⟩ := aSqrt_encl hDE hsD_eq
      have hsD_vp := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hsD hx
      have hYa : ∀ x, boxMemV2 b x → siMem (ziInfA ((mkSBox56 b).c.get axis) ((mkSBox56 b).w.get
        axis)) (x axis) :=
        fun x hx => siMem_ziInfA (hb.c_mem axis) (sBoxOk_delta_bound hb hx axis)
      have hnegG := siMem_negK (siMem_packQR56K cfg.gQ)
      obtain ⟨acc, hacc_eq, htail⟩ := opt_some_s htail
      have hacc : AEncl b (fun x =>
          (let gR : ℝ := (OxCompact.qrToQ cfg.gQ : ℝ)
           let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
           let fOpp := fin6Of opp; let fA1 := fin6Of a1; let fA2 := fin6Of a2
           let fB1 := fin6Of b1; let fB2 := fin6Of b2
           let diffC (k : Fin 6) : ℝ := restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x *
             x k
           x axis * dXPartY axis.val x * (gR / 12)
             + diffC fOpp * x fOpp * 2
             - (diffC fA1 * x fA1 * dXPartY da1 x + diffC fA2 * x fA2 * dXPartY da2 x) *
                 (upsX (x axis * x axis) (x fA1 * x fA1) (x fA2 * x fA2))⁻¹ * 2
             - (diffC fB1 * x fB1 * dXPartY db1 x + diffC fB2 * x fB2 * dXPartY db2 x) *
                 (upsX (x axis * x axis) (x fB1 * x fB1) (x fB2 * x fB2))⁻¹ * 2)
          + if cfg.lmMask axis then Real.sqrt (deltaXY x) * dihYPerm axis.val x * (gchi1R *
            -(OxCompact.qrToQ cfg.gQ : ℝ)) else 0) acc := by
        cases hlm : cfg.lmMask axis
        · simp only [hlm, Bool.not_false, ↓reduceIte] at hacc_eq
          have ha := Option.some.inj hacc_eq; subst ha
          convert halg using 1; funext x; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [hlm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc_eq
          obtain ⟨dih, hdih_eq, hacc_eq⟩ := opt_some_s hacc_eq
          have ha := Option.some.inj hacc_eq; subst ha
          have hdih := evalDihMobius_encl axis (fun x hx => hpos x hx axis) hdel hsD (fun x hx =>
            (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hdxOpp hdih_eq
          have hdvp := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hdih hx
          have hmul := aMulK_encl (aMulWith_encl hsD hdih (fun x hx => (hsD_vp x hx).1) (fun x hx =>
            (hdvp x hx).1) (fun x hx => (hsD_vp x hx).2) (fun x hx => (hdvp x hx).2)) (siMem_mul56K
            aGchi1_mem hnegG)
          convert aAdd_encl halg hmul using 1; funext x; simp only [↓reduceIte]
      by_cases hbp : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) = true
      · simp only [hbp, ↓reduceIte] at htail
        have h03 : axis = 0 ∨ axis = 3 := by
          have hb2 := (Bool.and_eq_true _ _).mp hbp |>.2
          rcases fin6_s axis with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl |
            exact Or.inr rfl | (exfalso; revert hb2; decide)
        rcases h03 with rfl | rfl
        · simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte] at htail
          have hR := Option.some.inj htail; subst hR
          have hc : siMem (siNegK aCBump) (-(125000 / 106929 : ℝ)) := siMem_negK aCBump_mem
          have hbV : siMem (siMul56K (siSubK (siMul56K ((mkSBox56 b).c.get 0) aCHalf) aC63_50)
            (siNegK aCBump))
              ((-(63 / 50 : ℝ) * -(125000 / 106929 : ℝ)) + ((1 / 2 : ℝ) * -(125000 / 106929 : ℝ)) *
                boxMidV2 b 0) := by
            convert siMem_mul56K (siMem_subK (siMem_mul56K (hb.c_mem 0) aCHalf_mem) aC63_50_mem) hc
              using 1; ring
          have hbG : siMem (siMul56K aCHalf (siNegK aCBump)) ((1 / 2 : ℝ) * -(125000 / 106929 : ℝ))
            := siMem_mul56K aCHalf_mem hc
          have hbVB : ∀ x, boxMemV2 b x → siMem (siMul56K (siSubK (siMul56K (ziInfA ((mkSBox56
            b).c.get 0) ((mkSBox56 b).w.get 0)) aCHalf) aC63_50) (siNegK aCBump))
              ((-(63 / 50 : ℝ) * -(125000 / 106929 : ℝ)) + ((1 / 2 : ℝ) * -(125000 / 106929 : ℝ)) *
                x 0) := fun x hx => by
            convert siMem_mul56K (siMem_subK (siMem_mul56K (hYa x hx) aCHalf_mem) aC63_50_mem) hc
              using 1; ring
          have hbt := mulAJ1_0_encl hsD (-(63 / 50 : ℝ) * -(125000 / 106929 : ℝ)) ((1 / 2 : ℝ) *
            -(125000 / 106929 : ℝ))
            (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbV hbG hbVB hbG siMem_zero
          have hcbm : cfg.hasBump = true := (Bool.and_eq_true _ _).mp hbp |>.1
          refine hcongr ?_ (aAdd_encl hacc hbt)
          funext x; unfold restDerivTarget; dsimp only [schlafliAxisTable, fin6Of, diffCFun,
            Fin.val_zero]
          simp only [fmod0, fmod1, fmod2, fmod3, fmod4, fmod5, hcbm, Bool.true_and,
            beq_self_eq_true, Bool.true_or, ↓reduceIte]
          cases cfg.lmMask 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> ring
        · simp only [val3_s, (by decide : (3 == 0) = false), Bool.false_eq_true, ↓reduceIte] at
          htail
          have hR := Option.some.inj htail; subst hR
          have hc : siMem aCBump (125000 / 106929 : ℝ) := aCBump_mem
          have hbV : siMem (siMul56K (siSubK (siMul56K ((mkSBox56 b).c.get 3) aCHalf) aC63_50)
            aCBump)
              ((-(63 / 50 : ℝ) * (125000 / 106929 : ℝ)) + ((1 / 2 : ℝ) * (125000 / 106929 : ℝ)) *
                boxMidV2 b 3) := by
            convert siMem_mul56K (siMem_subK (siMem_mul56K (hb.c_mem 3) aCHalf_mem) aC63_50_mem) hc
              using 1; ring
          have hbG : siMem (siMul56K aCHalf aCBump) ((1 / 2 : ℝ) * (125000 / 106929 : ℝ)) :=
            siMem_mul56K aCHalf_mem hc
          have hbVB : ∀ x, boxMemV2 b x → siMem (siMul56K (siSubK (siMul56K (ziInfA ((mkSBox56
            b).c.get 3) ((mkSBox56 b).w.get 3)) aCHalf) aC63_50) aCBump)
              ((-(63 / 50 : ℝ) * (125000 / 106929 : ℝ)) + ((1 / 2 : ℝ) * (125000 / 106929 : ℝ)) * x
                3) := fun x hx => by
            convert siMem_mul56K (siMem_subK (siMem_mul56K (hYa x hx) aCHalf_mem) aC63_50_mem) hc
              using 1; ring
          have hbt := mulAJ1_3_encl hsD (-(63 / 50 : ℝ) * (125000 / 106929 : ℝ)) ((1 / 2 : ℝ) *
            (125000 / 106929 : ℝ))
            (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbV hbG hbVB hbG siMem_zero
          have hcbm : cfg.hasBump = true := (Bool.and_eq_true _ _).mp hbp |>.1
          refine hcongr ?_ (aAdd_encl hacc hbt)
          funext x; unfold restDerivTarget; dsimp only [schlafliAxisTable, fin6Of, diffCFun, val3_s]
          simp only [fmod0, fmod1, fmod2, fmod3, fmod4, fmod5, hcbm, Bool.true_and, (by decide : (3
            == 0) = false), (by decide : (3 == 3) = true), Bool.or_true, Bool.false_eq_true,
            ↓reduceIte]
          cases cfg.lmMask 3 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> ring
      · have hbp_f : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) = false := by
          cases h : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) <;> simp_all
        simp only [hbp_f, Bool.false_eq_true, ↓reduceIte] at htail
        have hR := Option.some.inj htail; subst hR
        convert hacc using 1; funext x; unfold restDerivTarget; simp only [hbp_f,
          Bool.false_eq_true, ↓reduceIte, add_zero]
  rcases fin6_s axis with rfl | rfl | rfl | rfl | rfl | rfl

  · -- axis 0
    have htV := aMulK_encl (mulByYk_encl 0 hdx0 (fun x hx => (aCalcVBPB_mem hdx0 hx).1) (fun x hx =>
      (aCalcVBPB_mem hdx0 hx).2)) hg12_mem
    have htO := mkOppTermAJ_encl hv cfg 0 3 (by decide)
    have hm1 := mulDxBy2Term_encl cfg 0 1 (by decide) hdx2 (fun x hx => (aCalcVBPB_mem hdx2 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx2 hx).2)
    have hm2 := mulDxBy2Term_encl cfg 0 5 (by decide) hdx4 (fun x hx => (aCalcVBPB_mem hdx4 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx4 hx).2)
    have hm3 := mulDxBy2Term_encl cfg 0 2 (by decide) hdx1 (fun x hx => (aCalcVBPB_mem hdx1 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx1 hx).2)
    have hm4 := mulDxBy2Term_encl cfg 0 4 (by decide) hdx5 (fun x hx => (aCalcVBPB_mem hdx5 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx5 hx).2)
    obtain ⟨fA, hfA, hres⟩ := opt_some_s hres
    obtain ⟨fB, hfB, hres⟩ := opt_some_s hres
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hfA hfB
    have hFA := hmulFace 1 5 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm1 hm2; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfA
    have hFB := hmulFace 2 4 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm3 hm4; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfB
    exact hbody (by
      have h := aSub_encl (aSub_encl (aAdd_encl htV htO) (aDbl_encl hFA)) (aDbl_encl hFB)
      refine hcongr ?_ h
      funext x; dsimp only [schlafliAxisTable, fin6Of, diffCFun, ups3Fun, Fin.val_zero]; simp only
        [fmod0, fmod1, fmod2, fmod3, fmod4, fmod5]; ring) hdx3 hD_encl hres
  · -- axis 1
    have htV := aMulK_encl (mulByYk_encl 1 hdx1 (fun x hx => (aCalcVBPB_mem hdx1 hx).1) (fun x hx =>
      (aCalcVBPB_mem hdx1 hx).2)) hg12_mem
    have htO := mkOppTermAJ_encl hv cfg 1 4 (by decide)
    have hm1 := mulDxBy2Term_encl cfg 1 0 (by decide) hdx2 (fun x hx => (aCalcVBPB_mem hdx2 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx2 hx).2)
    have hm2 := mulDxBy2Term_encl cfg 1 5 (by decide) hdx3 (fun x hx => (aCalcVBPB_mem hdx3 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx3 hx).2)
    have hm3 := mulDxBy2Term_encl cfg 1 2 (by decide) hdx0 (fun x hx => (aCalcVBPB_mem hdx0 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx0 hx).2)
    have hm4 := mulDxBy2Term_encl cfg 1 3 (by decide) hdx5 (fun x hx => (aCalcVBPB_mem hdx5 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx5 hx).2)
    obtain ⟨fA, hfA, hres⟩ := opt_some_s hres
    obtain ⟨fB, hfB, hres⟩ := opt_some_s hres
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hfA hfB
    have hFA := hmulFace 0 5 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm1 hm2; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfA
    have hFB := hmulFace 2 3 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm3 hm4; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfB
    exact hbody (by
      have h := aSub_encl (aSub_encl (aAdd_encl htV htO) (aDbl_encl hFA)) (aDbl_encl hFB)
      refine hcongr ?_ h
      funext x; dsimp only [schlafliAxisTable, fin6Of, diffCFun, ups3Fun, Fin.val_one]; simp only
        [fmod0, fmod1, fmod2, fmod3, fmod4, fmod5]; ring) hdx4 hD_encl hres
  · -- axis 2
    have htV := aMulK_encl (mulByYk_encl 2 hdx2 (fun x hx => (aCalcVBPB_mem hdx2 hx).1) (fun x hx =>
      (aCalcVBPB_mem hdx2 hx).2)) hg12_mem
    have htO := mkOppTermAJ_encl hv cfg 2 5 (by decide)
    have hm1 := mulDxBy2Term_encl cfg 2 0 (by decide) hdx1 (fun x hx => (aCalcVBPB_mem hdx1 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx1 hx).2)
    have hm2 := mulDxBy2Term_encl cfg 2 4 (by decide) hdx3 (fun x hx => (aCalcVBPB_mem hdx3 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx3 hx).2)
    have hm3 := mulDxBy2Term_encl cfg 2 1 (by decide) hdx0 (fun x hx => (aCalcVBPB_mem hdx0 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx0 hx).2)
    have hm4 := mulDxBy2Term_encl cfg 2 3 (by decide) hdx4 (fun x hx => (aCalcVBPB_mem hdx4 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx4 hx).2)
    obtain ⟨fA, hfA, hres⟩ := opt_some_s hres
    obtain ⟨fB, hfB, hres⟩ := opt_some_s hres
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hfA hfB
    have hFA := hmulFace 0 4 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm1 hm2; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfA
    have hFB := hmulFace 1 3 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm3 hm4; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfB
    exact hbody (by
      have h := aSub_encl (aSub_encl (aAdd_encl htV htO) (aDbl_encl hFA)) (aDbl_encl hFB)
      refine hcongr ?_ h
      funext x; dsimp only [schlafliAxisTable, fin6Of, diffCFun, ups3Fun, Fin.val_two]; simp only
        [fmod0, fmod1, fmod2, fmod3, fmod4, fmod5]; ring) hdx5 hD_encl hres
  · -- axis 3
    have htV := aMulK_encl (mulByYk_encl 3 hdx3 (fun x hx => (aCalcVBPB_mem hdx3 hx).1) (fun x hx =>
      (aCalcVBPB_mem hdx3 hx).2)) hg12_mem
    have htO := mkOppTermAJ_encl hv cfg 3 0 (by decide)
    have hm1 := mulDxBy2Term_encl cfg 3 1 (by decide) hdx5 (fun x hx => (aCalcVBPB_mem hdx5 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx5 hx).2)
    have hm2 := mulDxBy2Term_encl cfg 3 2 (by decide) hdx4 (fun x hx => (aCalcVBPB_mem hdx4 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx4 hx).2)
    have hm3 := mulDxBy2Term_encl cfg 3 4 (by decide) hdx2 (fun x hx => (aCalcVBPB_mem hdx2 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx2 hx).2)
    have hm4 := mulDxBy2Term_encl cfg 3 5 (by decide) hdx1 (fun x hx => (aCalcVBPB_mem hdx1 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx1 hx).2)
    obtain ⟨fA, hfA, hres⟩ := opt_some_s hres
    obtain ⟨fB, hfB, hres⟩ := opt_some_s hres
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hfA hfB
    have hFA := hmulFace 1 2 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm1 hm2; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfA
    have hFB := hmulFace 4 5 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm3 hm4; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfB
    exact hbody (by
      have h := aSub_encl (aSub_encl (aAdd_encl htV htO) (aDbl_encl hFA)) (aDbl_encl hFB)
      refine hcongr ?_ h
      funext x; dsimp only [schlafliAxisTable, fin6Of, diffCFun, ups3Fun, val3_s]; simp only [fmod0,
        fmod1, fmod2, fmod3, fmod4, fmod5]; ring) hdx0 hD_encl hres
  · -- axis 4
    have htV := aMulK_encl (mulByYk_encl 4 hdx4 (fun x hx => (aCalcVBPB_mem hdx4 hx).1) (fun x hx =>
      (aCalcVBPB_mem hdx4 hx).2)) hg12_mem
    have htO := mkOppTermAJ_encl hv cfg 4 1 (by decide)
    have hm1 := mulDxBy2Term_encl cfg 4 0 (by decide) hdx5 (fun x hx => (aCalcVBPB_mem hdx5 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx5 hx).2)
    have hm2 := mulDxBy2Term_encl cfg 4 2 (by decide) hdx3 (fun x hx => (aCalcVBPB_mem hdx3 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx3 hx).2)
    have hm3 := mulDxBy2Term_encl cfg 4 3 (by decide) hdx2 (fun x hx => (aCalcVBPB_mem hdx2 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx2 hx).2)
    have hm4 := mulDxBy2Term_encl cfg 4 5 (by decide) hdx0 (fun x hx => (aCalcVBPB_mem hdx0 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx0 hx).2)
    obtain ⟨fA, hfA, hres⟩ := opt_some_s hres
    obtain ⟨fB, hfB, hres⟩ := opt_some_s hres
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hfA hfB
    have hFA := hmulFace 0 2 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm1 hm2; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfA
    have hFB := hmulFace 3 5 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm3 hm4; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfB
    exact hbody (by
      have h := aSub_encl (aSub_encl (aAdd_encl htV htO) (aDbl_encl hFA)) (aDbl_encl hFB)
      refine hcongr ?_ h
      funext x; dsimp only [schlafliAxisTable, fin6Of, diffCFun, ups3Fun, val4_s]; simp only [fmod0,
        fmod1, fmod2, fmod3, fmod4, fmod5]; ring) hdx1 hD_encl hres
  · -- axis 5
    have htV := aMulK_encl (mulByYk_encl 5 hdx5 (fun x hx => (aCalcVBPB_mem hdx5 hx).1) (fun x hx =>
      (aCalcVBPB_mem hdx5 hx).2)) hg12_mem
    have htO := mkOppTermAJ_encl hv cfg 5 2 (by decide)
    have hm1 := mulDxBy2Term_encl cfg 5 0 (by decide) hdx4 (fun x hx => (aCalcVBPB_mem hdx4 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx4 hx).2)
    have hm2 := mulDxBy2Term_encl cfg 5 1 (by decide) hdx3 (fun x hx => (aCalcVBPB_mem hdx3 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx3 hx).2)
    have hm3 := mulDxBy2Term_encl cfg 5 3 (by decide) hdx1 (fun x hx => (aCalcVBPB_mem hdx1 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx1 hx).2)
    have hm4 := mulDxBy2Term_encl cfg 5 4 (by decide) hdx0 (fun x hx => (aCalcVBPB_mem hdx0 hx).1)
      (fun x hx => (aCalcVBPB_mem hdx0 hx).2)
    obtain ⟨fA, hfA, hres⟩ := opt_some_s hres
    obtain ⟨fB, hfB, hres⟩ := opt_some_s hres
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hfA hfB
    have hFA := hmulFace 0 1 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm1 hm2; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfA
    have hFB := hmulFace 3 4 (by decide) (show AEncl b _ _ by have h := aAdd_encl hm3 hm4; simp only
      [SBoxC.get, SBoxW.get] at h; exact h) (by decide) hfB
    exact hbody (by
      have h := aSub_encl (aSub_encl (aAdd_encl htV htO) (aDbl_encl hFA)) (aDbl_encl hFB)
      refine hcongr ?_ h
      funext x; dsimp only [schlafliAxisTable, fin6Of, diffCFun, ups3Fun, val5_s]; simp only [fmod0,
        fmod1, fmod2, fmod3, fmod4, fmod5]; ring) hdx2 hD_encl hres

theorem evalRestGamma4AJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (cfg : RestFormulaCfg) (sig : Nat) (sq : List QR) {R : AJ}
    (hpos : ∀ x, boxMemV2 b x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    (hres : evalRestGamma4AJ cfg sig sq (mkSBox56 b) = some R) :
    AEncl b (restGamma4Target cfg) R := by
  have hb := mkSBox56_ok hv
  obtain ⟨hy, hx, hX, hS, hY⟩ := box_shared_mems hv
  have hdx0 := mkDx0A_encl hv hy hx hX hS hY
  have hdx1 := mkDx1A_encl hv hy hx hX hS hY
  have hdx2 := mkDx2A_encl hv hy hx hX hS hY
  have hdx3 := mkDx3A_encl hv hy hx hX hS hY
  have hdx4 := mkDx4A_encl hv hy hx hX hS hY
  have hdx5 := mkDx5A_encl hv hy hx hX hS hY
  have hD_encl := mkDeltaA_encl hv hy hx hX (fun i => by rcases fin6_s i with rfl | rfl | rfl | rfl
    | rfl | rfl <;> first | exact hdx0.v_mem | exact hdx1.v_mem | exact hdx2.v_mem | exact
    hdx3.v_mem | exact hdx4.v_mem | exact hdx5.v_mem) hY
  have hgQ := siMem_packQR56K cfg.gQ
  have hnegG := siMem_negK hgQ
  have hcB := siMem_packQR56K cfg.cB
  have hcC := siMem_packQR56K cfg.cC
  have hg12_mem : siMem (siPackQR56K (cfg.gQ.mul ⟨1, 11⟩)) ((OxCompact.qrToQ cfg.gQ : ℝ) / 12) := by
    have h := siMem_packQR56K (cfg.gQ.mul ⟨1, 11⟩)
    convert h using 1; rw [qrToQ_cast_r, qrToQ_cast_r]; unfold OxI.QR.mul; dsimp only; rw [show
      (cfg.gQ.d + 1) * (11 + 1) - 1 + 1 = (cfg.gQ.d + 1) * 12 by omega]; push_cast; field_simp
  have hcB_zero : cfg.cB.n = 0 → (OxCompact.qrToQ cfg.cB : ℝ) = 0 := fun h => by rw [qrToQ_cast_r];
    simp [h]
  have hcC_zero : cfg.cC.n = 0 → (OxCompact.qrToQ cfg.cC : ℝ) = 0 := fun h => by rw [qrToQ_cast_r];
    simp [h]
  unfold evalRestGamma4AJ at hres; dsimp only at hres
  obtain ⟨sD, hsD_eq, hres⟩ := opt_some_s hres
  obtain ⟨_, hsD⟩ := aSqrt_encl hD_encl hsD_eq
  have hsD_vp : ∀ x, boxMemV2 b x → siMem (aCalcVBPB (mkSBox56 b) sD).1 (Real.sqrt (deltaXY x)) ∧ ∀
    i : Fin 6, siMem (fgGet (aCalcVBPB (mkSBox56 b) sD).2 i) (partial1 i (fun y => Real.sqrt
    (deltaXY y)) x) := fun x hx => aCalcVBPB_mem hsD hx
  have hacc0 : AEncl b (fun x => Real.sqrt (deltaXY x) * ((OxCompact.qrToQ cfg.gQ : ℝ) / 12) + (8 *
    mm1) * (OxCompact.qrToQ cfg.gQ : ℝ))
      ⟨siAddK (aMulK sD (siPackQR56K (cfg.gQ.mul ⟨1, 11⟩))).v (siMul56K a8Mm1 (siPackQR56K cfg.gQ)),
       (aMulK sD (siPackQR56K (cfg.gQ.mul ⟨1, 11⟩))).g,
       (aMulK sD (siPackQR56K (cfg.gQ.mul ⟨1, 11⟩))).h⟩ := by
    have h := aEncl_const_add (aMulK_encl hsD hg12_mem) (siMem_mul56K a8Mm1_mem hgQ)
    refine ⟨h.valid, fun x hx => (h.diff2 x hx).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y => by ring),
      siMem_addK (aMulK_encl hsD hg12_mem).v_mem (siMem_mul56K a8Mm1_mem hgQ), ?_, ?_⟩
    · intro i; rw [show (fun x => Real.sqrt (deltaXY x) * ((OxCompact.qrToQ cfg.gQ : ℝ) / 12) + (8 *
      mm1) * (OxCompact.qrToQ cfg.gQ : ℝ)) =
        (fun x => (8 * mm1) * (OxCompact.qrToQ cfg.gQ : ℝ) + Real.sqrt (deltaXY x) *
          ((OxCompact.qrToQ cfg.gQ : ℝ) / 12)) from funext fun x => by ring]; exact h.g_mem i
    · intro i j ξ hξ; rw [show (fun x => Real.sqrt (deltaXY x) * ((OxCompact.qrToQ cfg.gQ : ℝ) / 12)
      + (8 * mm1) * (OxCompact.qrToQ cfg.gQ : ℝ)) =
        (fun x => (8 * mm1) * (OxCompact.qrToQ cfg.gQ : ℝ) + Real.sqrt (deltaXY x) *
          ((OxCompact.qrToQ cfg.gQ : ℝ) / 12)) from funext fun x => by ring]; exact h.e_mem i j ξ hξ
  have haddDih : ∀ (k : Fin 6) {dxOpp accA outA : AJ} {accF : (Fin 6 → ℝ) → ℝ},
      AEncl b (dXPartY (match k.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2))
        dxOpp →
      AEncl b accF accA →
      Option.casesOn (evalDihMobius (mkSBox56 b) k.val ((mkSBox56 b).c.get k) (ziInfA ((mkSBox56
        b).c.get k) ((mkSBox56 b).w.get k)) sD (aCalcVBPB (mkSBox56 b) sD).1 (aCalcVBPB (mkSBox56 b)
        sD).2 dxOpp ((sig / Nat.pow 4 k.val) % 4)) none (fun dih =>
        some (aAdd accA (if !cfg.lmMask k then aMulK dih (if k.val == 0 && cfg.cB.n != 0 then siAddK
          (siMul56K a4Mm1Pi (siNegK (siPackQR56K cfg.gQ))) (siPackQR56K cfg.cB) else siMul56K
          a4Mm1Pi (siNegK (siPackQR56K cfg.gQ)))
          else let c0 := siMul56K (siAddK aGchi0 (siMul56K ((mkSBox56 b).c.get k) aGchi1)) (siNegK
            (siPackQR56K cfg.gQ))
               let c := if k.val == 0 && cfg.cB.n != 0 then siAddK c0 (siPackQR56K cfg.cB) else c0
               let cg := siMul56K aGchi1 (siNegK (siPackQR56K cfg.gQ))
               let c0B := siMul56K (siAddK aGchi0 (siMul56K (ziInfA ((mkSBox56 b).c.get k)
                 ((mkSBox56 b).w.get k)) aGchi1)) (siNegK (siPackQR56K cfg.gQ))
               let cB' := if k.val == 0 && cfg.cB.n != 0 then siAddK c0B (siPackQR56K cfg.cB) else
                 c0B
               let (dv, dp) := aCalcVBPB (mkSBox56 b) dih
               match k.val with | 0 => mulAJ1_0 dih dv dp c cg cB' cg .zero | 1 => mulAJ1_1 dih dv
                 dp c cg cB' cg .zero | 2 => mulAJ1_2 dih dv dp c cg cB' cg .zero | 3 => mulAJ1_3
                 dih dv dp c cg cB' cg .zero | 4 => mulAJ1_4 dih dv dp c cg cB' cg .zero | _ =>
                 mulAJ1_5 dih dv dp c cg cB' cg .zero))) = some outA →
      AEncl b (fun x => accF x + dihYPerm k.val x * restDerivCoef cfg k x) outA := by
    intro k dxOpp accA outA accF hdxOpp hacc hstep
    obtain ⟨dih, hdih_eq, hstep⟩ := opt_some_s hstep
    have ho := Option.some.inj hstep; subst ho
    have hdih := evalDihMobius_encl k (fun x hx => hpos x hx k) hdel hsD (fun x hx => (hsD_vp x
      hx).1) (fun x hx => (hsD_vp x hx).2) hdxOpp hdih_eq
    have hdvp := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hdih hx
    have hYk : ∀ x, boxMemV2 b x → siMem (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) (x
      k) :=
      fun x hx => siMem_ziInfA (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
    have hcb_eq : (if k = 0 then (OxCompact.qrToQ cfg.cB : ℝ) else 0) = if k.val == 0 && cfg.cB.n !=
      0 then (OxCompact.qrToQ cfg.cB : ℝ) else 0 := by
      by_cases h0 : k = 0; · subst h0; by_cases hn : cfg.cB.n = 0 <;> simp [hn, hcB_zero]
      · simp [h0]
    cases hlm : cfg.lmMask k
    · simp only [Bool.not_false, ↓reduceIte]
      have hcm : siMem (if k.val == 0 && cfg.cB.n != 0 then siAddK (siMul56K a4Mm1Pi (siNegK
        (siPackQR56K cfg.gQ))) (siPackQR56K cfg.cB) else siMul56K a4Mm1Pi (siNegK (siPackQR56K
        cfg.gQ)))
          (4 * mm1 / Real.pi * -(OxCompact.qrToQ cfg.gQ : ℝ) + if k = 0 then (OxCompact.qrToQ cfg.cB
            : ℝ) else 0) := by
        rw [hcb_eq]; split_ifs
        · exact siMem_addK (siMem_mul56K a4Mm1Pi_mem hnegG) hcB
        · simpa using siMem_mul56K a4Mm1Pi_mem hnegG
      convert aAdd_encl hacc (aMulK_encl hdih hcm) using 1
      funext x; unfold restDerivCoef; simp only [hlm, Bool.false_eq_true, ↓reduceIte]; split_ifs <;>
        ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set c0R : ℝ := gchi0R * -(OxCompact.qrToQ cfg.gQ : ℝ) + if k = 0 then (OxCompact.qrToQ cfg.cB
        : ℝ) else 0
      set c1R : ℝ := gchi1R * -(OxCompact.qrToQ cfg.gQ : ℝ)
      have hbv_m : siMem (if k.val == 0 && cfg.cB.n != 0 then siAddK (siMul56K (siAddK aGchi0
        (siMul56K ((mkSBox56 b).c.get k) aGchi1)) (siNegK (siPackQR56K cfg.gQ))) (siPackQR56K
        cfg.cB) else siMul56K (siAddK aGchi0 (siMul56K ((mkSBox56 b).c.get k) aGchi1)) (siNegK
        (siPackQR56K cfg.gQ))) (c0R + c1R * boxMidV2 b k) := by
        have hm0 := siMem_mul56K (siMem_addK aGchi0_mem (siMem_mul56K (hb.c_mem k) aGchi1_mem))
          hnegG
        dsimp only [c0R, c1R]; rw [hcb_eq]; split_ifs
        · convert siMem_addK hm0 hcB using 1; ring
        · convert hm0 using 1; ring
      have hbg_m : siMem (siMul56K aGchi1 (siNegK (siPackQR56K cfg.gQ))) c1R := siMem_mul56K
        aGchi1_mem hnegG
      have hbvb_m : ∀ x, boxMemV2 b x → siMem (if k.val == 0 && cfg.cB.n != 0 then siAddK (siMul56K
        (siAddK aGchi0 (siMul56K (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) aGchi1))
        (siNegK (siPackQR56K cfg.gQ))) (siPackQR56K cfg.cB) else siMul56K (siAddK aGchi0 (siMul56K
        (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) aGchi1)) (siNegK (siPackQR56K
        cfg.gQ))) (c0R + c1R * x k) := fun x hx => by
        have hm0 := siMem_mul56K (siMem_addK aGchi0_mem (siMem_mul56K (hYk x hx) aGchi1_mem)) hnegG
        dsimp only [c0R, c1R]; rw [hcb_eq]; split_ifs
        · convert siMem_addK hm0 hcB using 1; ring
        · convert hm0 using 1; ring
      rcases fin6_s k with rfl | rfl | rfl | rfl | rfl | rfl
      · convert aAdd_encl hacc (mulAJ1_0_encl hdih c0R c1R (fun x hx => (hdvp x hx).1) (fun x hx =>
        (hdvp x hx).2) hbv_m hbg_m hbvb_m hbg_m siMem_zero) using 1
        funext x; unfold restDerivCoef; dsimp only [c0R, c1R]; simp only [hlm, ↓reduceIte]; ring
      · convert aAdd_encl hacc (mulAJ1_1_encl hdih c0R c1R (fun x hx => (hdvp x hx).1) (fun x hx =>
        (hdvp x hx).2) hbv_m hbg_m hbvb_m hbg_m siMem_zero) using 1
        funext x; unfold restDerivCoef; dsimp only [c0R, c1R]; simp only [hlm, ↓reduceIte,
          Fin.reduceEq, add_zero]; ring
      · convert aAdd_encl hacc (mulAJ1_2_encl hdih c0R c1R (fun x hx => (hdvp x hx).1) (fun x hx =>
        (hdvp x hx).2) hbv_m hbg_m hbvb_m hbg_m siMem_zero) using 1
        funext x; unfold restDerivCoef; dsimp only [c0R, c1R]; simp only [hlm, ↓reduceIte,
          Fin.reduceEq, add_zero]; ring
      · convert aAdd_encl hacc (mulAJ1_3_encl hdih c0R c1R (fun x hx => (hdvp x hx).1) (fun x hx =>
        (hdvp x hx).2) hbv_m hbg_m hbvb_m hbg_m siMem_zero) using 1
        funext x; unfold restDerivCoef; dsimp only [c0R, c1R]; simp only [hlm, ↓reduceIte,
          Fin.reduceEq, add_zero]; ring
      · convert aAdd_encl hacc (mulAJ1_4_encl hdih c0R c1R (fun x hx => (hdvp x hx).1) (fun x hx =>
        (hdvp x hx).2) hbv_m hbg_m hbvb_m hbg_m siMem_zero) using 1
        funext x; unfold restDerivCoef; dsimp only [c0R, c1R]; simp only [hlm, ↓reduceIte,
          Fin.reduceEq, add_zero]; ring
      · convert aAdd_encl hacc (mulAJ1_5_encl hdih c0R c1R (fun x hx => (hdvp x hx).1) (fun x hx =>
        (hdvp x hx).2) hbv_m hbg_m hbvb_m hbg_m siMem_zero) using 1
        funext x; unfold restDerivCoef; dsimp only [c0R, c1R]; simp only [hlm, ↓reduceIte,
          Fin.reduceEq, add_zero]; ring
  obtain ⟨a0, ha0, hres⟩ := opt_some_s hres
  obtain ⟨a1, ha1, hres⟩ := opt_some_s hres
  obtain ⟨a2, ha2, hres⟩ := opt_some_s hres
  obtain ⟨a3, ha3, hres⟩ := opt_some_s hres
  obtain ⟨a4, ha4, hres⟩ := opt_some_s hres
  obtain ⟨a5, ha5, hres⟩ := opt_some_s hres
  have hR := Option.some.inj hres; subst hR
  have h5 := haddDih 5 hdx2 (haddDih 4 hdx1 (haddDih 3 hdx0 (haddDih 2 hdx5 (haddDih 1 hdx4 (haddDih
    0 hdx3 hacc0 ha0) ha1) ha2) ha3) ha4) ha5
  let d0I := siSubK (siMul56K (mkSBox56 b).c.c0 aCHalf) aC63_50
  let d3I := siSubK (siMul56K (mkSBox56 b).c.c3 aCHalf) aC63_50
  let bumpAJ : AJ :=
    ⟨siMul56K (siSubK (siMul56K d3I d3I) (siMul56K d0I d0I)) aCBump,
     ⟨siNegK (siMul56K d0I aCBump), .zero, .zero, siMul56K d3I aCBump, .zero, .zero⟩,
     ⟨siNegK (siMul56K aCHalf aCBump), .zero, .zero, .zero, .zero, .zero,
      .zero, .zero, .zero, siMul56K aCHalf aCBump,
      .zero, .zero, .zero, .zero, .zero,
      .zero, .zero, .zero, .zero, .zero, .zero⟩⟩
  let baseG4F (x : Fin 6 → ℝ) : ℝ :=
    Real.sqrt (deltaXY x) * ((OxCompact.qrToQ cfg.gQ : ℝ) / 12) + (8 * mm1) * (OxCompact.qrToQ
      cfg.gQ : ℝ)
      + dihYPerm 0 x * restDerivCoef cfg 0 x + dihYPerm 1 x * restDerivCoef cfg 1 x
      + dihYPerm 2 x * restDerivCoef cfg 2 x + dihYPerm 3 x * restDerivCoef cfg 3 x
      + dihYPerm 4 x * restDerivCoef cfg 4 x + dihYPerm 5 x * restDerivCoef cfg 5 x
  have h6 : AEncl b (fun x => baseG4F x + (if cfg.hasBump then ((x 3 * (1/2) - 63/50)*(x 3 * (1/2) -
    63/50) - (x 0 * (1/2) - 63/50)*(x 0 * (1/2) - 63/50)) * (125000/106929 : ℝ) else 0))
      (if !cfg.hasBump then a5 else
        ⟨siAddK a5.v bumpAJ.v, ⟨siAddK a5.g.g0 bumpAJ.g.g0, a5.g.g1, a5.g.g2, siAddK a5.g.g3
            bumpAJ.g.g3, a5.g.g4, a5.g.g5⟩,
         ⟨siSubK a5.h.h00 (siMul56K aCHalf aCBump), a5.h.h10, a5.h.h11, a5.h.h20, a5.h.h21,
             a5.h.h22,
          a5.h.h30, a5.h.h31, a5.h.h32, siAddK a5.h.h33 (siMul56K aCHalf aCBump),
          a5.h.h40, a5.h.h41, a5.h.h42, a5.h.h43, a5.h.h44,
          a5.h.h50, a5.h.h51, a5.h.h52, a5.h.h53, a5.h.h54, a5.h.h55⟩⟩) := by
    cases hbm : cfg.hasBump
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero]; exact h5
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hbf : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => ((x 3 * (1/2) - 63/50)*(x 3 * (1/2) - 63/50) -
        (x 0 * (1/2) - 63/50)*(x 0 * (1/2) - 63/50)) * (125000/106929 : ℝ)) := by
        have := contDiff_coord6 0; have := contDiff_coord6 3; fun_prop
      have hd0 : siMem d0I (boxMidV2 b 0 * (1/2) - 63/50) := siMem_subK (siMem_mul56K (hb.c_mem 0)
        aCHalf_mem) aC63_50_mem
      have hd3 : siMem d3I (boxMidV2 b 3 * (1/2) - 63/50) := siMem_subK (siMem_mul56K (hb.c_mem 3)
        aCHalf_mem) aC63_50_mem
      have hbf_eq : ∀ (y : Fin 6 → ℝ) (i : Fin 6),
          partial1 i (fun z : Fin 6 → ℝ => ((z 3 * (1/2) - 63/50)*(z 3 * (1/2) - 63/50) - (z 0 *
            (1/2) - 63/50)*(z 0 * (1/2) - 63/50)) * (125000/106929 : ℝ)) y =
            if i = 0 then -(y 0 * (1/2) - 63/50) * (125000/106929 : ℝ)
            else if i = 3 then (y 3 * (1/2) - 63/50) * (125000/106929 : ℝ) else 0 := fun y i => by
        apply partial1_eq_of_hd (hbf.contDiffAt.of_le (by norm_num)) i
        have hy0 := hd_upd_y y i 0; have hy3 := hd_upd_y y i 3
        have hd := ((((hy3.mul_const (1/2)).sub_const (63/50)).mul ((hy3.mul_const (1/2)).sub_const
          (63/50))).sub
          (((hy0.mul_const (1/2)).sub_const (63/50)).mul ((hy0.mul_const (1/2)).sub_const
            (63/50)))).mul_const (125000/106929 : ℝ)
        refine hd.congr_deriv ?_; rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Function.update_self, Function.update_of_ne,
          mul_one, mul_zero, zero_mul, sub_zero, neg_zero] <;> ring
      have hbf_p2 : ∀ (ξ : Fin 6 → ℝ) (i j : Fin 6),
          partial2 j i (fun z : Fin 6 → ℝ => ((z 3 * (1/2) - 63/50)*(z 3 * (1/2) - 63/50) - (z 0 *
            (1/2) - 63/50)*(z 0 * (1/2) - 63/50)) * (125000/106929 : ℝ)) ξ =
            if i = 0 ∧ j = 0 then -((1/2 : ℝ) * (125000/106929))
            else if i = 3 ∧ j = 3 then (1/2 : ℝ) * (125000/106929) else 0 := fun ξ i j => by
        have hp_eq : (fun y => partial1 i (fun z : Fin 6 → ℝ => ((z 3 * (1/2) - 63/50)*(z 3 * (1/2)
          - 63/50) - (z 0 * (1/2) - 63/50)*(z 0 * (1/2) - 63/50)) * (125000/106929 : ℝ)) y) =
            fun y => if i = 0 then -(y 0 * (1/2) - 63/50) * (125000/106929 : ℝ)
                     else if i = 3 then (y 3 * (1/2) - 63/50) * (125000/106929 : ℝ) else 0 := funext
                       fun y => hbf_eq y i
        change partial1 j (fun y => partial1 i _ y) ξ = _
        rw [hp_eq]
        rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [Fin.isValue, ↓reduceIte, true_and]
          apply partial1_eq_of_hd (by have := contDiff_coord6 0; fun_prop) j
          exact ((((hd_upd_y ξ j 0).mul_const (1/2)).sub_const (63/50)).neg.mul_const _).congr_deriv
            (by
            rcases fin6_s j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.isValue,
              Fin.reduceEq, ↓reduceIte, false_and, true_and, and_false, and_self, mul_one, mul_zero,
              neg_zero, zero_mul, one_mul, neg_mul])
        · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and]
          apply partial1_eq_of_hd (contDiffAt_const) j; exact (hasDerivAt_const _ _).congr_deriv rfl
        · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and]
          apply partial1_eq_of_hd (contDiffAt_const) j; exact (hasDerivAt_const _ _).congr_deriv rfl
        · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, true_and]
          apply partial1_eq_of_hd (by have := contDiff_coord6 3; fun_prop) j
          exact ((((hd_upd_y ξ j 3).mul_const (1/2)).sub_const (63/50)).mul_const _).congr_deriv (by
            rcases fin6_s j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.isValue,
              Fin.reduceEq, ↓reduceIte, false_and, true_and, and_false, and_self, mul_one, mul_zero,
              zero_mul, one_mul, neg_mul])
        · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and]
          apply partial1_eq_of_hd (contDiffAt_const) j; exact (hasDerivAt_const _ _).congr_deriv rfl
        · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and]
          apply partial1_eq_of_hd (contDiffAt_const) j; exact (hasDerivAt_const _ _).congr_deriv rfl
      refine ⟨hv, fun x hx => (h5.diff2 x hx).add hbf.contDiffAt,
        siMem_addK h5.v_mem (siMem_mul56K (siMem_subK (siMem_mul56K hd3 hd3) (siMem_mul56K hd0 hd0))
          aCBump_mem), ?_, ?_⟩
      · intro i
        have hadd1 := partial1_add ((h5.diff2 _ h5.mid_mem).of_le (by norm_num))
          (hbf.contDiffAt.of_le (by norm_num)) i
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hadd1 ⊢
        rw [hadd1, hbf_eq]
        rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [fgGet, Fin.isValue, ↓reduceIte]
          have hg0 : siMem (siNegK (siMul56K d0I aCBump)) (-(boxMidV2 b 0 * (1/2) - 63/50) *
            (125000/106929 : ℝ)) := by
            convert siMem_negK (siMem_mul56K hd0 aCBump_mem) using 1; ring
          exact siMem_addK (h5.g_mem 0) hg0
        · simp only [fgGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]; exact h5.g_mem 1
        · simp only [fgGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]; exact h5.g_mem 2
        · simp only [fgGet, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          exact siMem_addK (h5.g_mem 3) (siMem_mul56K hd3 aCBump_mem)
        · simp only [fgGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]; exact h5.g_mem 4
        · simp only [fgGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]; exact h5.g_mem 5
      · intro i j ξ hξ
        have hadd2 := partial2_add (h5.diff2 ξ hξ) hbf.contDiffAt j i
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_s, val4_s, val5_s] at hadd2 ⊢
        rw [hadd2, hbf_p2]
        by_cases h00 : i = 0 ∧ j = 0
        · rcases h00 with ⟨rfl, rfl⟩
          simp only [fhGet, Fin.isValue, and_self, ↓reduceIte]
          rw [show partial2 0 0 baseG4F ξ + -((1/2 : ℝ) * (125000/106929)) = partial2 0 0 baseG4F ξ
            - (1/2 : ℝ) * (125000/106929) by ring]
          exact siMem_subK (h5.e_mem 0 0 ξ hξ) (siMem_mul56K aCHalf_mem aCBump_mem)
        · by_cases h33 : i = 3 ∧ j = 3
          · rcases h33 with ⟨rfl, rfl⟩
            simp only [fhGet, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
            exact siMem_addK (h5.e_mem 3 3 ξ hξ) (siMem_mul56K aCHalf_mem aCBump_mem)
          · simp only [h00, h33, ↓reduceIte, add_zero]
            have hhe : AnalyticBase56.fhGet (⟨siAddK a5.v bumpAJ.v, ⟨siAddK a5.g.g0 bumpAJ.g.g0,
              a5.g.g1, a5.g.g2, siAddK a5.g.g3 bumpAJ.g.g3, a5.g.g4, a5.g.g5⟩,
               ⟨siSubK a5.h.h00 (siMul56K aCHalf aCBump), a5.h.h10, a5.h.h11, a5.h.h20, a5.h.h21,
                   a5.h.h22,
                a5.h.h30, a5.h.h31, a5.h.h32, siAddK a5.h.h33 (siMul56K aCHalf aCBump),
                a5.h.h40, a5.h.h41, a5.h.h42, a5.h.h43, a5.h.h44,
                a5.h.h50, a5.h.h51, a5.h.h52, a5.h.h53, a5.h.h54, a5.h.h55⟩⟩ : AJ).h i j =
                  AnalyticBase56.fhGet a5.h i j := by
              rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_s j with rfl |
                rfl | rfl | rfl | rfl | rfl <;>
                first | exact absurd ⟨rfl, rfl⟩ h00 | exact absurd ⟨rfl, rfl⟩ h33 | rfl
            rw [hhe]; exact h5.e_mem i j ξ hξ
  cases hcc : (cfg.cC.n == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfin := aEncl_const_add h6 hcC
    have hfeq : restGamma4Target cfg = fun x => (OxCompact.qrToQ cfg.cC : ℝ) + (baseG4F x + if
      cfg.hasBump then ((x 3 * (1/2) - 63/50)*(x 3 * (1/2) - 63/50) - (x 0 * (1/2) - 63/50)*(x 0 *
      (1/2) - 63/50)) * (125000/106929 : ℝ) else 0) := by
      funext x; unfold restGamma4Target; dsimp only [baseG4F]; ring
    rw [hfeq]
    exact ⟨hv, hfin.diff2, (by rw [add_comm]; exact siMem_addK h6.v_mem hcC), hfin.g_mem,
      hfin.e_mem⟩
  · simp only [↓reduceIte]
    have hn0 : cfg.cC.n = 0 := by simpa using hcc
    convert h6 using 1; funext x; unfold restGamma4Target; dsimp only [baseG4F]; rw [hcC_zero hn0];
      ring

theorem evalRestGamma4BallAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (cfg : RestFormulaCfg) (cBall : QR) (sig : Nat) (sq : List QR) {R : AJ}
    (hpos : ∀ x, boxMemV2 b x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    (hres : evalRestGamma4BallAJ cfg cBall sig sq (mkSBox56 b) = some R) :
    AEncl b (fun x => restGamma4Target cfg x +
      (OxCompact.qrToQ cBall : ℝ) * ((6627 / 2500 - x 0) * (x 0 - 15397 / 6250) -
        ((x 1 - 2) * (x 1 - 2) + (x 2 - 2) * (x 2 - 2) + (x 3 - 2) * (x 3 - 2) +
         (x 4 - 2) * (x 4 - 2) + (x 5 - 2) * (x 5 - 2)))) R := by
  have hb := mkSBox56_ok hv
  unfold evalRestGamma4BallAJ at hres; dsimp only at hres
  obtain ⟨g4, hg4_eq, hres⟩ := opt_some_s hres
  have hR := Option.some.inj hres; subst hR
  have hg4 := evalRestGamma4AJ_encl hv cfg sig sq hpos hdel hg4_eq
  set cb : ℝ := (OxCompact.qrToQ cBall : ℝ)
  set penF : (Fin 6 → ℝ) → ℝ := fun x =>
    cb * ((6627 / 2500 - x 0) * (x 0 - 15397 / 6250) -
      ((x 1 - 2) * (x 1 - 2) + (x 2 - 2) * (x 2 - 2) + (x 3 - 2) * (x 3 - 2) +
       (x 4 - 2) * (x 4 - 2) + (x 5 - 2) * (x 5 - 2)))
  have hpenC2 : ContDiff ℝ 2 penF := by
    have := contDiff_coord6 0; have := contDiff_coord6 1; have := contDiff_coord6 2
    have := contDiff_coord6 3; have := contDiff_coord6 4; have := contDiff_coord6 5
    fun_prop
  have hp1 : ∀ (y : Fin 6 → ℝ) (i : Fin 6), partial1 i penF y =
      match i.val with
      | 0 => ((6627 / 2500 + 15397 / 6250) - (y 0 + y 0)) * cb
      | 1 => (y 1 - 2) * -(cb + cb)
      | 2 => (y 2 - 2) * -(cb + cb)
      | 3 => (y 3 - 2) * -(cb + cb)
      | 4 => (y 4 - 2) * -(cb + cb)
      | _ => (y 5 - 2) * -(cb + cb) := fun y i => by
    apply partial1_eq_of_hd (hpenC2.contDiffAt.of_le (by norm_num)) i
    have hd0 := ((hasDerivAt_const (y i) (6627 / 2500 : ℝ)).sub (hd_upd_y y i 0)).mul ((hd_upd_y y i
      0).sub_const (15397 / 6250 : ℝ))
    have hd1 := ((hd_upd_y y i 1).sub_const (2 : ℝ)).mul ((hd_upd_y y i 1).sub_const (2 : ℝ))
    have hd2 := ((hd_upd_y y i 2).sub_const (2 : ℝ)).mul ((hd_upd_y y i 2).sub_const (2 : ℝ))
    have hd3 := ((hd_upd_y y i 3).sub_const (2 : ℝ)).mul ((hd_upd_y y i 3).sub_const (2 : ℝ))
    have hd4 := ((hd_upd_y y i 4).sub_const (2 : ℝ)).mul ((hd_upd_y y i 4).sub_const (2 : ℝ))
    have hd5 := ((hd_upd_y y i 5).sub_const (2 : ℝ)).mul ((hd_upd_y y i 5).sub_const (2 : ℝ))
    have hd := (hd0.sub ((((hd1.add hd2).add hd3).add hd4).add hd5)).const_mul cb
    refine hd.congr_deriv ?_
    rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring
  have hcb := siMem_packQR56K cBall
  have hn2cb := siMem_negK (siMem_dblK hcb)
  have hd_mem : ∀ k : Fin 6, k ≠ 0 → siMem (siSubK ((mkSBox56 b).c.get k) aCTwo) (boxMidV2 b k - 2)
    :=
    fun k _ => siMem_subK (hb.c_mem k) aCTwo_mem
  have hpen_encl : AEncl b penF
      ⟨siMul56K (siSubK (siMul56K (siSubK aC2hP (mkSBox56 b).c.c0) (siSubK (mkSBox56 b).c.c0
        aC2hMHi))
          (siAddK (siAddK (siAddK (siMul56K (siSubK (mkSBox56 b).c.c1 aCTwo) (siSubK (mkSBox56
            b).c.c1 aCTwo))
                                  (siMul56K (siSubK (mkSBox56 b).c.c2 aCTwo) (siSubK (mkSBox56
                                    b).c.c2 aCTwo)))
                          (siMul56K (siSubK (mkSBox56 b).c.c3 aCTwo) (siSubK (mkSBox56 b).c.c3
                            aCTwo)))
                  (siAddK (siMul56K (siSubK (mkSBox56 b).c.c4 aCTwo) (siSubK (mkSBox56 b).c.c4
                    aCTwo))
                          (siMul56K (siSubK (mkSBox56 b).c.c5 aCTwo) (siSubK (mkSBox56 b).c.c5
                            aCTwo)))))
        (siPackQR56K cBall),
       ⟨siMul56K (siSubK (siAddK aC2hP aC2hMHi) (siDblK (mkSBox56 b).c.c0)) (siPackQR56K cBall),
        siMul56K (siSubK (mkSBox56 b).c.c1 aCTwo) (siNegK (siDblK (siPackQR56K cBall))),
        siMul56K (siSubK (mkSBox56 b).c.c2 aCTwo) (siNegK (siDblK (siPackQR56K cBall))),
        siMul56K (siSubK (mkSBox56 b).c.c3 aCTwo) (siNegK (siDblK (siPackQR56K cBall))),
        siMul56K (siSubK (mkSBox56 b).c.c4 aCTwo) (siNegK (siDblK (siPackQR56K cBall))),
        siMul56K (siSubK (mkSBox56 b).c.c5 aCTwo) (siNegK (siDblK (siPackQR56K cBall)))⟩,
       ⟨siNegK (siDblK (siPackQR56K cBall)),
        .zero, siNegK (siDblK (siPackQR56K cBall)),
        .zero, .zero, siNegK (siDblK (siPackQR56K cBall)),
        .zero, .zero, .zero, siNegK (siDblK (siPackQR56K cBall)),
        .zero, .zero, .zero, .zero, siNegK (siDblK (siPackQR56K cBall)),
        .zero, .zero, .zero, .zero, .zero, siNegK (siDblK (siPackQR56K cBall))⟩⟩ := by
    refine ⟨hv, fun _ _ => hpenC2.contDiffAt, ?_, ?_, ?_⟩
    · have h0 := siMem_mul56K (siMem_subK aC2hP_mem (hb.c_mem 0)) (siMem_subK (hb.c_mem 0)
      aC2hMHi_mem)
      have h1 := siMem_mul56K (hd_mem 1 (by decide)) (hd_mem 1 (by decide))
      have h2 := siMem_mul56K (hd_mem 2 (by decide)) (hd_mem 2 (by decide))
      have h3 := siMem_mul56K (hd_mem 3 (by decide)) (hd_mem 3 (by decide))
      have h4 := siMem_mul56K (hd_mem 4 (by decide)) (hd_mem 4 (by decide))
      have h5 := siMem_mul56K (hd_mem 5 (by decide)) (hd_mem 5 (by decide))
      convert siMem_mul56K (siMem_subK h0 (siMem_addK (siMem_addK (siMem_addK h1 h2) h3) (siMem_addK
        h4 h5))) hcb using 1
      · rfl
      · dsimp only [penF, cb]; ring
    · intro i; rw [hp1]
      rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact siMem_mul56K (siMem_subK (siMem_addK aC2hP_mem aC2hMHi_mem) (siMem_dblK (hb.c_mem 0)))
        hcb
      · exact siMem_mul56K (hd_mem 1 (by decide)) hn2cb
      · exact siMem_mul56K (hd_mem 2 (by decide)) hn2cb
      · exact siMem_mul56K (hd_mem 3 (by decide)) hn2cb
      · exact siMem_mul56K (hd_mem 4 (by decide)) hn2cb
      · exact siMem_mul56K (hd_mem 5 (by decide)) hn2cb
    · intro i j ξ _
      have hp2e : partial2 j i penF ξ = partial1 j (fun y => partial1 i penF y) ξ := rfl
      rw [hp2e]
      have hcd0 : ContDiff ℝ 1 (fun y : Fin 6 → ℝ => ((6627 / 2500 + 15397 / 6250) - (y 0 + y 0)) *
        cb) := by
        have := contDiff_coord6 0; fun_prop
      have hcdk : ∀ j1 : Fin 6, ContDiff ℝ 1 (fun y : Fin 6 → ℝ => (y j1 - 2) * -(cb + cb)) := fun
        j1 => by
        have := contDiff_coord6 j1; fun_prop
      have hd_0 : ∀ j2 : Fin 6, partial1 j2 (fun y : Fin 6 → ℝ => ((6627 / 2500 + 15397 / 6250) - (y
        0 + y 0)) * cb) ξ =
          if j2 = 0 then -(cb + cb) else 0 := fun j2 => by
        apply partial1_eq_of_hd hcd0.contDiffAt j2
        refine (((hasDerivAt_const _ (6627 / 2500 + 15397 / 6250 : ℝ)).sub ((hd_upd_y ξ j2 0).add
          (hd_upd_y ξ j2 0))).mul_const cb).congr_deriv ?_
        by_cases h : j2 = 0
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      have hd_k : ∀ j1 j2 : Fin 6, partial1 j2 (fun y : Fin 6 → ℝ => (y j1 - 2) * -(cb + cb)) ξ =
          if j2 = j1 then -(cb + cb) else 0 := fun j1 j2 => by
        apply partial1_eq_of_hd (hcdk j1).contDiffAt j2
        refine (((hd_upd_y ξ j2 j1).sub_const 2).mul_const (-(cb + cb))).congr_deriv ?_
        by_cases h : j2 = j1
        · subst h; simp
        · simp [h, Ne.symm h]
      have hpen_p2 : partial1 j (fun y => partial1 i penF y) ξ = if j = i then -(cb + cb) else 0 :=
        by
        rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show (fun y => partial1 0 penF y) = (fun y => ((6627 / 2500 + 15397 / 6250) - (y 0 + y
          0)) * cb) from funext fun y => hp1 y 0, hd_0 j]
        · rw [show (fun y => partial1 1 penF y) = (fun y => (y 1 - 2) * -(cb + cb)) from funext fun
          y => hp1 y 1, hd_k 1 j]
        · rw [show (fun y => partial1 2 penF y) = (fun y => (y 2 - 2) * -(cb + cb)) from funext fun
          y => hp1 y 2, hd_k 2 j]
        · rw [show (fun y => partial1 3 penF y) = (fun y => (y 3 - 2) * -(cb + cb)) from funext fun
          y => hp1 y 3, hd_k 3 j]
        · rw [show (fun y => partial1 4 penF y) = (fun y => (y 4 - 2) * -(cb + cb)) from funext fun
          y => hp1 y 4, hd_k 4 j]
        · rw [show (fun y => partial1 5 penF y) = (fun y => (y 5 - 2) * -(cb + cb)) from funext fun
          y => hp1 y 5, hd_k 5 j]
      rw [hpen_p2]
      by_cases hij : j = i
      · rw [ite_eq_left hij, hij]
        rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hn2cb
      · rw [ite_eq_right hij]
        rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_s j with rfl | rfl |
          rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hij | exact siMem_zero
  refine ⟨hv, fun x hx => (hg4.diff2 x hx).add hpenC2.contDiffAt, siMem_addK hg4.v_mem
    hpen_encl.v_mem, ?_, ?_⟩
  · intro i; rw [partial1_add ((hg4.diff2 _ hg4.mid_mem).of_le (by norm_num))
    (hpenC2.contDiffAt.of_le (by norm_num)) i]
    rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_addK (hg4.g_mem 0) (hpen_encl.g_mem 0)
    · exact siMem_addK (hg4.g_mem 1) (hpen_encl.g_mem 1)
    · exact siMem_addK (hg4.g_mem 2) (hpen_encl.g_mem 2)
    · exact siMem_addK (hg4.g_mem 3) (hpen_encl.g_mem 3)
    · exact siMem_addK (hg4.g_mem 4) (hpen_encl.g_mem 4)
    · exact siMem_addK (hg4.g_mem 5) (hpen_encl.g_mem 5)
  · intro i j ξ hξ; rw [partial2_add (hg4.diff2 ξ hξ) hpenC2.contDiffAt j i]
    have hp2_off : i ≠ j → partial2 j i penF ξ = 0 := fun hne => by
      have hp2e : partial2 j i penF ξ = partial1 j (fun y => partial1 i penF y) ξ := rfl
      rw [hp2e]
      have hcd0 : ContDiff ℝ 1 (fun y : Fin 6 → ℝ => ((6627 / 2500 + 15397 / 6250) - (y 0 + y 0)) *
        cb) := by
        have := contDiff_coord6 0; fun_prop
      have hcdk : ∀ j1 : Fin 6, ContDiff ℝ 1 (fun y : Fin 6 → ℝ => (y j1 - 2) * -(cb + cb)) := fun
        j1 => by
        have := contDiff_coord6 j1; fun_prop
      rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (fun y => partial1 0 penF y) = (fun y => ((6627 / 2500 + 15397 / 6250) - (y 0 + y
        0)) * cb) from funext fun y => hp1 y 0]; apply partial1_eq_of_hd hcd0.contDiffAt j
        exact (((hasDerivAt_const _ (6627 / 2500 + 15397 / 6250 : ℝ)).sub ((hd_upd_y ξ j 0).add
          (hd_upd_y ξ j 0))).mul_const cb).congr_deriv (by simp [hne])
      · rw [show (fun y => partial1 1 penF y) = (fun y => (y 1 - 2) * -(cb + cb)) from funext fun y
        => hp1 y 1]; apply partial1_eq_of_hd (hcdk 1).contDiffAt j; exact (((hd_upd_y ξ j
        1).sub_const 2).mul_const (-(cb + cb))).congr_deriv (by simp [hne])
      · rw [show (fun y => partial1 2 penF y) = (fun y => (y 2 - 2) * -(cb + cb)) from funext fun y
        => hp1 y 2]; apply partial1_eq_of_hd (hcdk 2).contDiffAt j; exact (((hd_upd_y ξ j
        2).sub_const 2).mul_const (-(cb + cb))).congr_deriv (by simp [hne])
      · rw [show (fun y => partial1 3 penF y) = (fun y => (y 3 - 2) * -(cb + cb)) from funext fun y
        => hp1 y 3]; apply partial1_eq_of_hd (hcdk 3).contDiffAt j; exact (((hd_upd_y ξ j
        3).sub_const 2).mul_const (-(cb + cb))).congr_deriv (by simp [hne])
      · rw [show (fun y => partial1 4 penF y) = (fun y => (y 4 - 2) * -(cb + cb)) from funext fun y
        => hp1 y 4]; apply partial1_eq_of_hd (hcdk 4).contDiffAt j; exact (((hd_upd_y ξ j
        4).sub_const 2).mul_const (-(cb + cb))).congr_deriv (by simp [hne])
      · rw [show (fun y => partial1 5 penF y) = (fun y => (y 5 - 2) * -(cb + cb)) from funext fun y
        => hp1 y 5]; apply partial1_eq_of_hd (hcdk 5).contDiffAt j; exact (((hd_upd_y ξ j
        5).sub_const 2).mul_const (-(cb + cb))).congr_deriv (by simp [hne])
    by_cases hij : i = j
    · subst j; rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact siMem_addK (hg4.e_mem 0 0 ξ hξ) (hpen_encl.e_mem 0 0 ξ hξ)
      · exact siMem_addK (hg4.e_mem 1 1 ξ hξ) (hpen_encl.e_mem 1 1 ξ hξ)
      · exact siMem_addK (hg4.e_mem 2 2 ξ hξ) (hpen_encl.e_mem 2 2 ξ hξ)
      · exact siMem_addK (hg4.e_mem 3 3 ξ hξ) (hpen_encl.e_mem 3 3 ξ hξ)
      · exact siMem_addK (hg4.e_mem 4 4 ξ hξ) (hpen_encl.e_mem 4 4 ξ hξ)
      · exact siMem_addK (hg4.e_mem 5 5 ξ hξ) (hpen_encl.e_mem 5 5 ξ hξ)
    · rw [hp2_off hij, add_zero]
      rcases fin6_s i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_s j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hij
      · exact hg4.e_mem 0 1 ξ hξ
      · exact hg4.e_mem 0 2 ξ hξ
      · exact hg4.e_mem 0 3 ξ hξ
      · exact hg4.e_mem 0 4 ξ hξ
      · exact hg4.e_mem 0 5 ξ hξ
      · exact hg4.e_mem 1 0 ξ hξ
      · exact absurd rfl hij
      · exact hg4.e_mem 1 2 ξ hξ
      · exact hg4.e_mem 1 3 ξ hξ
      · exact hg4.e_mem 1 4 ξ hξ
      · exact hg4.e_mem 1 5 ξ hξ
      · exact hg4.e_mem 2 0 ξ hξ
      · exact hg4.e_mem 2 1 ξ hξ
      · exact absurd rfl hij
      · exact hg4.e_mem 2 3 ξ hξ
      · exact hg4.e_mem 2 4 ξ hξ
      · exact hg4.e_mem 2 5 ξ hξ
      · exact hg4.e_mem 3 0 ξ hξ
      · exact hg4.e_mem 3 1 ξ hξ
      · exact hg4.e_mem 3 2 ξ hξ
      · exact absurd rfl hij
      · exact hg4.e_mem 3 4 ξ hξ
      · exact hg4.e_mem 3 5 ξ hξ
      · exact hg4.e_mem 4 0 ξ hξ
      · exact hg4.e_mem 4 1 ξ hξ
      · exact hg4.e_mem 4 2 ξ hξ
      · exact hg4.e_mem 4 3 ξ hξ
      · exact absurd rfl hij
      · exact hg4.e_mem 4 5 ξ hξ
      · exact hg4.e_mem 5 0 ξ hξ
      · exact hg4.e_mem 5 1 ξ hξ
      · exact hg4.e_mem 5 2 ξ hξ
      · exact hg4.e_mem 5 3 ξ hξ
      · exact hg4.e_mem 5 4 ξ hξ
      · exact absurd rfl hij

theorem evalRestDerivBallAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : QR) (sm : Nat) (sq : List QR) {R : AJ}
    (hpos : ∀ x, boxMemV2 b x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, boxMemV2 b x → 0 < deltaXY x)
    (hres : evalRestDerivBallAJ axis cfg cBall sm sq (mkSBox56 b) = some R) :
    AEncl b (restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ)) R := by
  have hb := mkSBox56_ok hv
  obtain ⟨hy, hx, hX, hS, hY⟩ := box_shared_mems hv
  have hdx0 := mkDx0A_encl hv hy hx hX hS hY
  have hdx1 := mkDx1A_encl hv hy hx hX hS hY
  have hdx2 := mkDx2A_encl hv hy hx hX hS hY
  have hdx3 := mkDx3A_encl hv hy hx hX hS hY
  have hdx4 := mkDx4A_encl hv hy hx hX hS hY
  have hdx5 := mkDx5A_encl hv hy hx hX hS hY
  have hD_encl := mkDeltaA_encl hv hy hx hX (fun i => by rcases fin6_s i with rfl | rfl | rfl | rfl
    | rfl | rfl <;> first | exact hdx0.v_mem | exact hdx1.v_mem | exact hdx2.v_mem | exact
    hdx3.v_mem | exact hdx4.v_mem | exact hdx5.v_mem) hY
  have h2c : (OxCompact.qrToQ (cBall.mul ⟨2, 0⟩) : ℝ) = 2 * (OxCompact.qrToQ cBall : ℝ) := by
    unfold OxI.QR.mul; simp only [OxCompact.qrToQ_def, Int.cast_mul, Int.cast_ofNat]
    push_cast; rw [show (cBall.d + 1) * 1 - 1 = cBall.d from by omega]; ring
  have hc2b : siMem (siPackQR56K (cBall.mul ⟨2, 0⟩)) (2 * (OxCompact.qrToQ cBall : ℝ)) := by
    rw [← h2c]; exact siMem_packQR56K _
  unfold evalRestDerivBallAJ at hres; dsimp only at hres
  obtain ⟨drv, hdrv_eq, hres⟩ := opt_some_s hres
  have hdrv := evalRestDerivAJ_encl hv axis cfg sm sq hpos hdel hdrv_eq
  obtain ⟨sD, hsD_eq, hres⟩ := opt_some_s hres
  have hR := Option.some.inj hres; subst hR
  obtain ⟨_, hsD⟩ := aSqrt_encl hD_encl hsD_eq
  have hsD_vp : ∀ x, boxMemV2 b x → siMem (aCalcVBPB (mkSBox56 b) sD).1 (Real.sqrt (deltaXY x)) ∧ ∀
    i : Fin 6, siMem (fgGet (aCalcVBPB (mkSBox56 b) sD).2 i) (partial1 i (fun y => Real.sqrt
    (deltaXY y)) x) := fun x hx => aCalcVBPB_mem hsD hx
  have hbv : siMem (siMul56K (siSubK ((mkSBox56 b).c.get axis) aCTwo) (siPackQR56K (cBall.mul ⟨2,
    0⟩)))
      (-(2 * (2 * (OxCompact.qrToQ cBall : ℝ))) + (2 * (OxCompact.qrToQ cBall : ℝ)) * boxMidV2 b
        axis) := by
    convert siMem_mul56K (siMem_subK (hb.c_mem axis) aCTwo_mem) hc2b using 1; ring
  have hbvb : ∀ x, boxMemV2 b x → siMem (siMul56K (siSubK (ziInfA ((mkSBox56 b).c.get axis)
    ((mkSBox56 b).w.get axis)) aCTwo) (siPackQR56K (cBall.mul ⟨2, 0⟩)))
      (-(2 * (2 * (OxCompact.qrToQ cBall : ℝ))) + (2 * (OxCompact.qrToQ cBall : ℝ)) * x axis) := fun
        x hx => by
    convert siMem_mul56K (siMem_subK (siMem_ziInfA (hb.c_mem axis) (sBoxOk_delta_bound hb hx axis))
      aCTwo_mem) hc2b using 1; ring
  have hpen : AEncl b (fun x => Real.sqrt (deltaXY x) * (-(2 * (2 * (OxCompact.qrToQ cBall : ℝ))) +
    (2 * (OxCompact.qrToQ cBall : ℝ)) * x axis))
      (let pv := siMul56K (siSubK ((mkSBox56 b).c.get axis) aCTwo) (siPackQR56K (cBall.mul ⟨2, 0⟩))
       let pvb := siMul56K (siSubK (ziInfA ((mkSBox56 b).c.get axis) ((mkSBox56 b).w.get axis))
         aCTwo) (siPackQR56K (cBall.mul ⟨2, 0⟩))
       let c2b := siPackQR56K (cBall.mul ⟨2, 0⟩)
       let (svb, spb) := aCalcVBPB (mkSBox56 b) sD
       match axis.val with
       | 0 => mulAJ1_0 sD svb spb pv c2b pvb c2b .zero
       | 1 => mulAJ1_1 sD svb spb pv c2b pvb c2b .zero
       | 2 => mulAJ1_2 sD svb spb pv c2b pvb c2b .zero
       | 3 => mulAJ1_3 sD svb spb pv c2b pvb c2b .zero
       | 4 => mulAJ1_4 sD svb spb pv c2b pvb c2b .zero
       | _ => mulAJ1_5 sD svb spb pv c2b pvb c2b .zero) := by
    rcases fin6_s axis with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mulAJ1_0_encl hsD _ _ (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbv
      hc2b hbvb hc2b siMem_zero
    · exact mulAJ1_1_encl hsD _ _ (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbv
      hc2b hbvb hc2b siMem_zero
    · exact mulAJ1_2_encl hsD _ _ (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbv
      hc2b hbvb hc2b siMem_zero
    · exact mulAJ1_3_encl hsD _ _ (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbv
      hc2b hbvb hc2b siMem_zero
    · exact mulAJ1_4_encl hsD _ _ (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbv
      hc2b hbvb hc2b siMem_zero
    · exact mulAJ1_5_encl hsD _ _ (fun x hx => (hsD_vp x hx).1) (fun x hx => (hsD_vp x hx).2) hbv
      hc2b hbvb hc2b siMem_zero
  have hsub := aSub_encl hdrv hpen
  have hfeq : (fun x => restDerivTarget axis cfg x - Real.sqrt (deltaXY x) * (-(2 * (2 *
    (OxCompact.qrToQ cBall : ℝ))) + (2 * (OxCompact.qrToQ cBall : ℝ)) * x axis)) =
      restDerivBallTarget axis cfg (OxCompact.qrToQ cBall : ℝ) := funext fun x => by unfold
        restDerivBallTarget; ring
  rw [hfeq] at hsub
  rcases fin6_s axis with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsub

end Kepler.Nli.Engines.RestCompact
