/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.Bridges

/-!
# Bridges Euler Cos

Kepler.Nli.Engines.LpCompact.BridgesEulerCos — Split DAG Fold Soundness for `LpCompact`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)


/-! ### DAG 3: `mkEulerTaumNodes` (Euler-factored `taumCombo + affine`) -/

/-- Exact `taumCombo + affine` target matching `mkEulerTaumNodes`. -/
noncomputable def eulerTaumTarget (aDih c0 : ℝ) (cy : Fin 6 → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
    aDih * dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + c0 +
    ∑ i : Fin 6, x i * cy i

private theorem fold_eulerSolidBlock (acc0 : List ((Fin 6 → ℝ) → ℝ))
    (hlen0 : acc0.length = 51) (hinv0 : LpDeltaInv acc0) :
    ∃ f more, FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
        some (f :: more ++ acc0) ∧ more.length = 12 ∧
      ∀ x, f x = 2 * Real.arctan (Real.sqrt (deltaXY x) *
        (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) := by
  obtain ⟨n51, h_n51⟩ := opaque_fn (fun x => x 1 * x 2)
  obtain ⟨n52, h_n52⟩ := opaque_fn (fun x => x 0 * n51 x)
  obtain ⟨n53, h_n53⟩ := opaque_fn (fun x => n52 x * 2)
  obtain ⟨n54, h_n54⟩ := opaque_fn (fun x => x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
  obtain ⟨n55, h_n55⟩ := opaque_fn (fun x => x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
  obtain ⟨n56, h_n56⟩ := opaque_fn (fun x => n54 x + n55 x)
  obtain ⟨n57, h_n57⟩ := opaque_fn (fun x => x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  obtain ⟨n58, h_n58⟩ := opaque_fn (fun x => n56 x + n57 x)
  obtain ⟨n59, h_n59⟩ := opaque_fn (fun x => n53 x + n58 x)
  obtain ⟨n60, h_n60⟩ := opaque_fn (fun x => (n59 x)⁻¹)
  obtain ⟨n61, h_n61⟩ := opaque_fn (fun x => Real.sqrt (deltaXY x) * n60 x)
  obtain ⟨n62, h_n62⟩ := opaque_fn (fun x => Real.arctan (n61 x))
  obtain ⟨n63, h_n63⟩ := opaque_fn (fun x => n62 x * 2)
  set mSol : List ((Fin 6 → ℝ) → ℝ) := [n63, n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52,
    n51]
  have hfoldSol : FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
      some (mSol ++ acc0) := by
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by
          rw [hlen0]; exact hi)
    have hd0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ acc0) (51 + q.length) = some f := fun f q _ hm => by
          rw [← hlen0]
          exact get_head_lp f q acc0 hm
    have st0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ acc0) (51 + q.length) = some f := fun f p q _ hm => by
          rw [← hlen0]
          exact get_in_m_lp p q acc0 f hm
    have hy0 : idxGetG acc0 0 = some (fun x => x 0) := hinv0.hy 0
    have hy1 : idxGetG acc0 1 = some (fun x => x 1) := hinv0.hy 1
    have hy2 : idxGetG acc0 2 = some (fun x => x 2) := hinv0.hy 2
    have s0 : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hy1, hy2]
      rw [h_n51]
    have s1 : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go0 _ 0 (by omega), hy0, show (51 : Nat) = 51 + [].length from rfl, hd0 n51 []]
      rw [h_n52]
    have s2 : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (52 : Nat) = 51 + [n51].length from rfl, hd0 n52 _, go0 _ 14 (by omega), hinv0.hc2]
      rw [h_n53]
    have s3 : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1]
      rw [h_n54]
    have s4 : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2]
      rw [h_n55]
    have s5 : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, st0 n54 [n55] _, show (55 : Nat)
        = 51 + [n54, n53, n52, n51].length from rfl, hd0 n55 _]
      rw [h_n56]
    have s6 : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3]
      rw [h_n57]
    have s7 : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 :=
      by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52,
      n51].length from rfl, st0 n56 [n57] _, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52,
      n51].length from rfl, hd0 n57 _]; rw [h_n58]
    have s8 : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59
      := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, st0 n53 [n58, n57, n56, n55, n54] _,
        show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n58 _]
      rw [h_n59]
    have s9 : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some
      n60 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n59
        _]
      rw [h_n60]
    have s10 : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60)
      = some n61 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54,
        n53, n52, n51].length from rfl, hd0 n60 _]
      rw [h_n61]
    have s11 : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11
      61 0) = some n62 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from
        rfl, hd0 n61 _]
      rw [h_n62]
    have s12 : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0)
      (mk2 4 62 14) = some n63 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length
        from rfl, hd0 n62 _, go0 _ 14 (by omega), hinv0.hc2]
      rw [h_n63]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl))))))))))))
  refine ⟨n63, _, hfoldSol, rfl, fun x => ?_⟩
  have hn59 : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    unfold twoEulerAY
    simp only [h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]
  simp only [h_n63, h_n62, h_n61, h_n60]
  rw [hn59]
  ring

private theorem fold_eulerTaumTail (b idx0 idx1 idx2 : Nat) (aDih c0 : OxI.QR)
    (accD2 : List ((Fin 6 → ℝ) → ℝ)) (hlenD2 : accD2.length = b)
    (hinvD2 : LpDeltaInv accD2) (n63 fd0 fd1 fd2 : (Fin 6 → ℝ) → ℝ)
    (hget_63 : idxGetG accD2 63 = some n63) (h63_lt : 63 < b)
    (hget_d0 : idxGetG accD2 idx0 = some fd0) (hd0_lt : idx0 < b)
    (hget_d1 : idxGetG accD2 idx1 = some fd1) (hd1_lt : idx1 < b)
    (hget_d2 : idxGetG accD2 idx2 = some fd2) (hd2_lt : idx2 < b) :
    ∃ f more, FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mkc aDih, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4) 22,
       mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 idx0 (b+3),
       mk2 4 idx1 (b+5), mk2 2 (b+8) (b+9),
       mk2 4 idx2 (b+7), mk2 2 (b+10) (b+11),
       mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] accD2 =
        some (f :: more ++ accD2) ∧ more.length = 16 ∧
      ∀ x, f x = n63 x + (fd0 x * ((x 0 - 2) * ((25 / 13 : ℝ) * const1) + (qrToQ aDih : ℝ)) +
        fd1 x * ((x 1 - 2) * ((25 / 13 : ℝ) * const1)) +
        fd2 x * ((x 2 - 2) * ((25 / 13 : ℝ) * const1))) - sol0 + (qrToQ c0 : ℝ) := by
  set u0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - 2
  set u1 : (Fin 6 → ℝ) → ℝ := fun x => u0 x * ((25 / 13 : ℝ) * const1)
  set u2 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set u3 : (Fin 6 → ℝ) → ℝ := fun x => u1 x + u2 x
  set u4 : (Fin 6 → ℝ) → ℝ := fun x => x 1 - 2
  set u5 : (Fin 6 → ℝ) → ℝ := fun x => u4 x * ((25 / 13 : ℝ) * const1)
  set u6 : (Fin 6 → ℝ) → ℝ := fun x => x 2 - 2
  set u7 : (Fin 6 → ℝ) → ℝ := fun x => u6 x * ((25 / 13 : ℝ) * const1)
  set u8 : (Fin 6 → ℝ) → ℝ := fun x => fd0 x * u3 x
  set u9 : (Fin 6 → ℝ) → ℝ := fun x => fd1 x * u5 x
  set u10 : (Fin 6 → ℝ) → ℝ := fun x => u8 x + u9 x
  set u11 : (Fin 6 → ℝ) → ℝ := fun x => fd2 x * u7 x
  set u12 : (Fin 6 → ℝ) → ℝ := fun x => u10 x + u11 x
  set u13 : (Fin 6 → ℝ) → ℝ := fun x => n63 x + u12 x
  set u14 : (Fin 6 → ℝ) → ℝ := fun x => u13 x - sol0
  set u15 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ c0 : ℝ)
  set u16 : (Fin 6 → ℝ) → ℝ := fun x => u14 x + u15 x
  set mTail : List ((Fin 6 → ℝ) → ℝ) := [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4,
    u3, u2, u1, u0]
  have hfTail : FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mkc aDih, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4) 22,
       mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 idx0 (b+3),
       mk2 4 idx1 (b+5), mk2 2 (b+8) (b+9),
       mk2 4 idx2 (b+7), mk2 2 (b+10) (b+11),
       mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] accD2 =
      some (mTail ++ accD2) := by
    have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b →
        idxGetG (m ++ accD2) idx = idxGetG accD2 idx := fun m idx hi => idxGetG_append m accD2 idx
          (by rw [hlenD2]; exact hi)
    have hdD : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ accD2) (b + q.length) = some f := fun f q _ hm => by
          rw [← hlenD2]
          exact get_head_lp f q accD2 hm
    have stD : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ accD2) (b + q.length) = some f := fun f p q _ hm => by
          rw [← hlenD2]
          exact get_in_m_lp p q accD2 f hm
    have hyD0 : idxGetG accD2 0 = some (fun x => x 0) := hinvD2.hy 0
    have hyD1 : idxGetG accD2 1 = some (fun x => x 1) := hinvD2.hy 1
    have hyD2 : idxGetG accD2 2 = some (fun x => x 2) := hinvD2.hy 2
    have h64b : 64 ≤ b := h63_lt
    have r0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hyD0, hinvD2.hc2]
    have r1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b = b + [].length from rfl, hdD u0 [], goD _ 22 (by omega), hinvD2.hRhoSlope]
    have r2 : evalLpFunI ([u1, u0] ++ accD2) (mkc aDih) = some u2 := rfl
    have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 2 (b+1) (b+2)) = some u3 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, show b+2 = b + [u1, u0].length from
        rfl, hdD u2 _]
    have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u4 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]
    have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega),
        hinvD2.hRhoSlope]
    have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u6 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]
    have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+6) 22) = some u7 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length
      from rfl, hdD u6 _, goD _ 22 (by omega), hinvD2.hRhoSlope]
    have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 idx0 (b+3))
      = some u8 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd0_lt, hget_d0, show b+3 = b + [u2, u1,
        u0].length from rfl, stD u3 [u7, u6, u5, u4] _]
    have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 idx1 (b+5))
      = some u9 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd1_lt, hget_d1, show b+5 = b + [u4, u3,
        u2, u1, u0].length from rfl, stD u5 [u8, u7, u6] _]
    have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) =
      some u10 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1,
        u0].length from rfl, stD u8 [u9] _, show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1,
        u0].length from rfl, hdD u9 _]
    have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2)
        (mk2 4 idx2 (b+7))
      = some u11 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd2_lt, hget_d2, show b+7 = b + [u6, u5,
        u4, u3, u2, u1, u0].length from rfl, stD u7 [u10, u9, u8] _]
    have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2
      (b+10) (b+11)) = some u12 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2,
        u1, u0].length from rfl, stD u10 [u11] _, show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3,
        u2, u1, u0].length from rfl, hdD u11 _]
    have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2
      63 (b+12)) = some u13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 63 h63_lt, hget_63, show b+12 = b +
        [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _]
    have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2)
      (mk2 3 (b+13) 20) = some u14 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+13 = b + [u12, u11, u10, u9, u8, u7, u6,
        u5, u4, u3, u2, u1, u0].length from rfl, hdD u13 _, goD _ 20 (by omega), hinvD2.hSol0]
    have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++
      accD2) (mkc c0) = some u15 := rfl
    have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++
      accD2) (mk2 2 (b+14) (b+15)) = some u16 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7,
        u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u15] _, show b+15 = b + [u14, u13,
        u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u15 _]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 rfl))))))))))))))))
  exact ⟨u16, _, hfTail, rfl, fun _ => rfl⟩

theorem fold_mkEulerTaumNodes {root : CBox6} (hcond : LpDeltaCond root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i =>
        (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨n63, moreSol, hfoldSol, hmoreSol, hSolid⟩ := fold_eulerSolidBlock acc0 hlen0 hinv0
  let mSol := n63 :: moreSol
  set accS := mSol ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append mSol
  have hlenS : accS.length = 64 := by
    simp only [accS, mSol, List.length_append, List.length_cons, hlen0, hmoreSol]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + moreSol.length by omega]
    exact get_head_lp n63 moreSol acc0
  -- Fold the 3 dihedral blocks d0, d1, d2
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock hcond 0 (by omega) t0 accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by
    simp only [accD0, List.length_append, hld0, hlenS, b1, b0]
    omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock hcond 1 (by omega) t1 accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by
    simp only [accD1, List.length_append, hld1, hlenD0, b2]
    omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock hcond 2 (by omega) t2 accD1 hinvD1
  rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1
  have hinvD2 : LpDeltaInv accD2 := hinvD1.append (fd2 :: md2)
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hget_63 : idxGetG accD2 63 = some n63 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS := by
      simp [accD2, accD1, accD0, List.append_assoc]
    rw [hm, idxGetG_append _ accS 63 (by rw [hlenS]; omega), hget63]
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 := by simp [accD2, accD1,
      List.append_assoc]
    rw [hm, idxGetG_append _ accD0 _ (by rw [hlenD0]; simp only [List.length_cons] at hld0; omega)]
    have heq : b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length := by
      rw [hlenS]; simp only [List.length_cons] at hld0; omega
    rw [heq]; exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [show accD2 = (fd2 :: md2) ++ accD1 from rfl,
        idxGetG_append _ accD1 _ (by rw [hlenD1]; simp only [List.length_cons] at hld1; omega)]
    have heq : b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length := by
      rw [hlenD0]; simp only [List.length_cons] at hld1; omega
    rw [heq]; exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    have heq : b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length := by
      rw [hlenD1]; simp only [List.length_cons] at hld2; omega
    rw [heq]; exact get_head_lp fd2 md2 accD1
  have hd0_lt : (b0 + (lpDihBlock 0 t0 b0).length - 1) < b := by
    simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
  have hd1_lt : (b1 + (lpDihBlock 1 t1 b1).length - 1) < b := by
    simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
  have hd2_lt : (b2 + (lpDihBlock 2 t2 b2).length - 1) < b := by
    simp only [List.length_cons] at hld2; omega
  obtain ⟨u16, moreTail, hfTail, hmoreTail, hTail⟩ :=
    fold_eulerTaumTail b _ _ _ aDih c0 accD2 hlenD2 hinvD2 n63 fd0 fd1 fd2
      hget_63 (by omega) hget_d0 hd0_lt hget_d1 hd1_lt hget_d2 hd2_lt
  let mTail := u16 :: moreTail
  -- Fold trailing affine terms
  set accT := mTail ++ accD2
  have hinvT : LpPreludeInv accT := (hinvD2.append mTail).toLpPreludeInv
  have hlenT : accT.length = b + 17 := by
    simp only [accT, mTail, List.length_append, List.length_cons, hlenD2, hmoreTail]
    omega
  have htopT : idxGetG accT (accT.length - 1) = some u16 := by
    simp only [accT, mTail, List.cons_append, List.length_cons, Nat.add_sub_cancel]
    exact idxGetG_cons_top u16 _
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT u16 hinvT htopT
  rw [hlenT, show b + 17 - 1 = b + 16 from by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢
    exact hall
  · rw [hfOut_eq x]
    have hsum0 : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum0]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcond.coord_pos x hx 0) (hcond.coord_pos x hx 1) (hcond.coord_pos x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hcond.delta_pos x hx)
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [eulerTaumTarget, hTail x, hSolid x, hdxy, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx,
      cycDihY]
    linarith

/-! ### DAG 4: `mkCosElimNodes` (0-`atan`, 0-`inv`, 0-`Delta` `-sin(L - pi/2)`) -/

/-- Target after bounding a dihedral cosine using the linear angle estimate. -/
noncomputable def cosElimTarget (dihSlot : Fin 3) (negSign : Bool) (Lc0 : ℝ) (Ly : Fin 6 → ℝ)
    (rem : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let L := Lc0 + ∑ i : Fin 6, x i * Ly i
  let cosBnd := if negSign then negSinPoly11 (L - Real.pi / 2) + rem else negSinPoly11 (L - Real.pi
    / 2) - rem
  let (i1, i2, i3, i4, i5, i6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
    match dihSlot.val with
    | 0 => (0, 1, 2, 3, 4, 5)
    | 1 => (1, 0, 2, 4, 3, 5)
    | _ => (2, 0, 1, 5, 3, 4)
  let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
  let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
  let su := Real.sqrt (upsX x1 x2 x6) * Real.sqrt (upsX x1 x3 x5)
  let d4 := deltaX4 x1 x2 x3 x4 x5 x6
  if negSign then d4 - cosBnd * su else cosBnd * su - d4

private theorem fold_cosElimTail (b : Nat) (negSign : Bool)
    (p19 : (Fin 6 → ℝ) → ℝ) (accP : List ((Fin 6 → ℝ) → ℝ))
    (u0 u1 u2 u3 v0 v1 v2 v3 : OxI.QR)
    (hlenP : accP.length = b + 20) (hinvP : LpPreludeInv accP)
    (hgetCos : idxGetG accP (b + 19) = some p19) :
  ∀ (i1 i2 i3 i4 i5 i6 : Fin 6)
    (_ : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
        + x i6 * x i6 = sumX x),
    ∃ ff fs,
      FoldI evalLpFunI
        (upsBlock (6 + i1.val) (6 + i2.val) (6 + i6.val) (b + 20) ++
         upsBlock (6 + i1.val) (6 + i3.val) (6 + i5.val) (b + 20 + 6) ++
         [mks (b + 20 + 5) u0 u1 u2 u3, mks (b + 20 + 11) v0 v1 v2 v3,
          mk2 4 (b + 20 + 12) (b + 20 + 12 + 1)] ++
         [mk2 2 6 7, mk2 2 (b + 20 + 12 + 3) 8, mk2 2 9 10, mk2 2 (b + 20 + 12 + 3 + 2) 11,
          mk2 2 (b + 20 + 12 + 3 + 1) (b + 20 + 12 + 3 + 3)] ++
         d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val)
           (b + 20 + 12 + 3 + 4) (b + 20 + 12 + 3 + 5) ++
         [mk2 4 (b + 19) (b + 20 + 12 + 2),
          if negSign then mk2 3 (b + 20 + 12 + 3 + 5 + 8) (b + 20 + 12 + 3 + 5 + 9)
          else mk2 3 (b + 20 + 12 + 3 + 5 + 9) (b + 20 + 12 + 3 + 5 + 8)]) accP = some (ff :: fs)
            ∧
      (∀ x,
        let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
        let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
        let su := Real.sqrt (upsX x1 x2 x6) * Real.sqrt (upsX x1 x3 x5)
        let d4 := deltaX4 x1 x2 x3 x4 x5 x6
        ff x = if negSign then d4 - p19 x * su else p19 x * su - d4) := by
  intro i1 i2 i3 i4 i5 i6 hpermS
  set b1 := b + 20; set b2 := b1 + 12; set b3 := b2 + 3; set b4 := b3 + 5; set b5 := b4 + 9
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock i1 i2 i6 accP hinvP
  rw [hlenP] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
  set accU1 := (fu1 :: mu1) ++ accP
  have hinvU1 : LpPreludeInv accU1 := hinvP.append (fu1 :: mu1)
  have hlenU1 : accU1.length = b1 + 6 := by simp [accU1, hlu1, hlenP, b1]; omega
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock i1 i3 i5 accU1 hinvU1
  rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5)
  set accU2 := (fu2 :: mu2) ++ accU1
  have hinvU2 : LpPreludeInv accU2 := hinvU1.append (fu2 :: mu2)
  have hlenU2 : accU2.length = b2 := by simp [accU2, hlu2, hlenU1, b2]; omega
  set fs1 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fu1 x)
  set fs2 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fu2 x)
  set fsu : (Fin 6 → ℝ) → ℝ := fun x => fs1 x * fs2 x
  have hgu1 : idxGetG accU2 (b1 + 5) = some fu1 := by
    have hbefore : b1 + 5 < accU1.length := by rw [hlenU1]; omega
    rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl, idxGetG_append _ accU1 _ hbefore,
        show b1 + 5 = accP.length + mu1.length from by rw [hlenP, hlu1]]
    exact get_head_lp fu1 mu1 accP
  have hgu2 : idxGetG accU2 (b1 + 11) = some fu2 := by
    rw [show b1 + 11 = accU1.length + mu2.length from by rw [hlenU1, hlu2]]; exact get_head_lp fu2
      mu2 accU1
  have hfSu : FoldI evalLpFunI [mks (b1 + 5) u0 u1 u2 u3, mks (b1 + 11) v0 v1 v2 v3, mk2 4 b2 (b2
    + 1)] accU2 =
      some ([fsu, fs2, fs1] ++ accU2) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl))
    · simp only [evalLpFunI, evalLpFun, mks]; rw [hgu1]
    · simp only [evalLpFunI, evalLpFun, mks]
      rw [idxGetG_cons_old _ _ _ (by rw [hlenU2]; simp [b2]), hgu2]
    · simp only [evalLpFunI, evalLpFun, mk2]
      rw [show fs2 :: fs1 :: accU2 = [fs2, fs1] ++ accU2 from rfl,
          show b2 + 1 = accU2.length + [fs1].length from by rw [hlenU2]; rfl, get_head_lp fs2
            [fs1] accU2,
          show b2 = accU2.length + [].length from by rw [hlenU2]; rfl, get_in_m_lp [fs2] [] accU2
            fs1]
  set accSu := [fsu, fs2, fs1] ++ accU2
  have hinvSu : LpPreludeInv accSu := hinvU2.append [fsu, fs2, fs1]
  have hlenSu : accSu.length = b3 := by simp [accSu, hlenU2, b3]
  -- S = x0+x1+x2+x3+x4+x5 (5 nodes)
  set s0f : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
  set s1f : (Fin 6 → ℝ) → ℝ := fun x => s0f x + x 2 * x 2
  set s2f : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3 + x 4 * x 4
  set s3f : (Fin 6 → ℝ) → ℝ := fun x => s2f x + x 5 * x 5
  set s4f : (Fin 6 → ℝ) → ℝ := fun x => s1f x + s3f x
  have hs4_eq : s4f = sumX := by funext x; unfold sumX; simp only [s4f, s3f, s2f, s1f, s0f]; ring
  have hfS : FoldI evalLpFunI [mk2 2 6 7, mk2 2 b3 8, mk2 2 9 10, mk2 2 (b3+2) 11, mk2 2 (b3+1)
    (b3+3)] accSu =
      some ([sumX, s3f, s2f, s1f, s0f] ++ accSu) := by
    have hlenSu24 : 24 ≤ accSu.length := hinvSu.hlen
    have hx0 : idxGetG accSu 6 = some (fun x => x 0 * x 0) := hinvSu.hx 0
    have hx1 : idxGetG accSu 7 = some (fun x => x 1 * x 1) := hinvSu.hx 1
    have hx2 : idxGetG accSu 8 = some (fun x => x 2 * x 2) := hinvSu.hx 2
    have hx3 : idxGetG accSu 9 = some (fun x => x 3 * x 3) := hinvSu.hx 3
    have hx4 : idxGetG accSu 10 = some (fun x => x 4 * x 4) := hinvSu.hx 4
    have hx5 : idxGetG accSu 11 = some (fun x => x 5 * x 5) := hinvSu.hx 5
    have k0 : evalLpFunI accSu (mk2 2 6 7) = some s0f := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hx0, hx1]
    have k1 : evalLpFunI ([s0f] ++ accSu) (mk2 2 b3 8) = some s1f := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b3 = accSu.length + [].length from by rw [hlenSu]; rfl, get_head_lp s0f [] accSu,
          idxGetG_append [s0f] accSu 8 (by omega), hx2]
    have k2 : evalLpFunI ([s1f, s0f] ++ accSu) (mk2 2 9 10) = some s2f := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append _ accSu 9 (by omega), hx3, idxGetG_append _ accSu 10 (by omega), hx4]
    have k3 : evalLpFunI ([s2f, s1f, s0f] ++ accSu) (mk2 2 (b3+2) 11) = some s3f := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b3+2 = accSu.length + [s1f, s0f].length from by rw [hlenSu]; rfl, get_head_lp s2f _
        accSu,
          idxGetG_append _ accSu 11 (by omega), hx5]
    have k4 : evalLpFunI ([s3f, s2f, s1f, s0f] ++ accSu) (mk2 2 (b3+1) (b3+3)) = some sumX := by
      rw [← hs4_eq]; simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b3+1 = accSu.length + [s0f].length from by rw [hlenSu]; rfl, get_in_m_lp [s3f, s2f]
        [s0f] accSu s1f,
          show b3+3 = accSu.length + [s2f, s1f, s0f].length from by rw [hlenSu]; rfl, get_head_lp
            s3f _ accSu]
    exact fold_cons_eq k0 (fold_cons_eq k1 (fold_cons_eq k2 (fold_cons_eq k3 (fold_cons_eq k4
      rfl))))
  set accS := [sumX, s3f, s2f, s1f, s0f] ++ accSu
  have hinvS : LpPreludeInv accS := hinvSu.append [sumX, s3f, s2f, s1f, s0f]
  have hlenS : accS.length = b4 := by simp [accS, hlenSu, b4]
  have hgetS : idxGetG accS (b3 + 4) = some sumX := by
    rw [show b3 + 4 = accSu.length + [s3f, s2f, s1f, s0f].length from by rw [hlenSu]; rfl]
    exact get_head_lp sumX _ accSu
  obtain ⟨md4, hfd4, hld4⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 (b3 + 4) accS hinvS hgetS
    (by rw [hlenS]; simp [b4]) hpermS
  rw [hlenS] at hfd4
  set fd4 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 *
    x i4) (x i5 * x i5) (x i6 * x i6)
  set accD4 := (fd4 :: md4) ++ accS
  have hlenD4 : accD4.length = b5 := by simp [accD4, hld4, hlenS, b5]; omega
  -- Final 2 nodes: cos_bnd * su, then root!
  set fProd : (Fin 6 → ℝ) → ℝ := fun x => p19 x * fsu x
  set fRoot : (Fin 6 → ℝ) → ℝ := if negSign then fun x => fd4 x - fProd x else fun x => fProd x -
    fd4 x
  have hgetCosD4 : idxGetG accD4 (b + 19) = some p19 := by
    have hm : accD4 = ((fd4 :: md4) ++ [sumX, s3f, s2f, s1f, s0f] ++ [fsu, fs2, fs1] ++
        (fu2 :: mu2) ++ (fu1 :: mu1)) ++ accP := by
      simp [accD4, accS, accSu, accU2, accU1, List.append_assoc]
    rw [hm, idxGetG_append _ accP (b + 19) (by rw [hlenP]; omega), hgetCos]
  have hgetSuD4 : idxGetG accD4 (b2 + 2) = some fsu := by
    have hm : accD4 = ((fd4 :: md4) ++ [sumX, s3f, s2f, s1f, s0f]) ++ accSu := by
      simp [accD4, accS, List.append_assoc]
    rw [hm, idxGetG_append _ accSu (b2 + 2) (by rw [hlenSu]; simp [b3]),
        show b2 + 2 = accU2.length + [fs2, fs1].length from by rw [hlenU2]; rfl]
    exact get_head_lp fsu [fs2, fs1] accU2
  have hgetD4 : idxGetG accD4 (b4 + 8) = some fd4 := by
    rw [show b4 + 8 = accS.length + md4.length from by rw [hlenS, hld4]]
    exact get_head_lp fd4 md4 accS
  have hfRoot : FoldI evalLpFunI [mk2 4 (b + 19) (b2 + 2),
      if negSign then mk2 3 (b4 + 8) b5 else mk2 3 b5 (b4 + 8)] accD4 =
      some (fRoot :: fProd :: accD4) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgetCosD4, hgetSuD4]
    · cases negSign <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLpFunI, evalLpFun, mk2, fRoot]
        rw [idxGetG_cons_old fProd accD4 (b4 + 8) (by rw [hlenD4]; simp [b5]), hgetD4,
            show b5 = accD4.length from hlenD4.symm, idxGetG_cons_top fProd accD4]
  refine ⟨fRoot, fProd :: accD4, ?_, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain hfu1 hfu2) hfSu) hfS) hfd4) hfRoot
    simp only [List.append_assoc] at hall ⊢
    exact hall
  · cases negSign <;> simp [fRoot, fProd, fsu, fs1, fs2, fu1, fu2, fd4]

private theorem fold_cosAffinePrefix (Lc0 : OxI.QR) (Ly : Fin 6 → OxI.QR) :
    ∃ (accT : List ((Fin 6 → ℝ) → ℝ)) (fT : (Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (lpPreludeNodes ++ [mkc Lc0, mk2 3 24 17] ++
        appendAffineTerms Ly 0 25 26) [] = some accT ∧
      accT.length = 26 + (appendAffineTerms Ly 0 25 26).length ∧ LpPreludeInv accT ∧
      idxGetG accT (25 + (appendAffineTerms Ly 0 25 26).length) = some fT ∧
      ∀ x, fT x = (qrToQ Lc0 : ℝ) + (∑ i : Fin 6, x i * (qrToQ (Ly i) : ℝ)) - Real.pi / 2 := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  set fLc0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ Lc0 : ℝ)
  set fT0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ Lc0 : ℝ) - Real.pi / 2
  have hfT0 : FoldI evalLpFunI [mkc Lc0, mk2 3 24 17] acc0 = some (fT0 :: fLc0 :: acc0) := by
    have h0 : evalLpFunI acc0 (mkc Lc0) = some fLc0 := rfl
    refine fold_cons_eq h0 (fold_cons_eq ?_ rfl)
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show (24 : Nat) = acc0.length from hl0.symm, idxGetG_cons_top fLc0 acc0,
        idxGetG_cons_old fLc0 acc0 17 (by rw [hl0]; omega), hinv0.hPi2]
  set accT0 := fT0 :: fLc0 :: acc0
  have hinvT0 : LpPreludeInv accT0 := hinv0.append [fT0, fLc0]
  have hlenT0 : accT0.length = 26 := by simp [accT0, hl0]
  have htopT0 : idxGetG accT0 (accT0.length - 1) = some fT0 := by
    simp only [accT0, List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top fT0 _
  obtain ⟨fT, mT, hfTAff, hlenT, hfT_eq⟩ := fold_appendAffineTerms Ly 0 accT0 fT0 hinvT0 htopT0
  rw [hlenT0, show 26 - 1 = 25 from rfl] at hfTAff
  set accT := fT :: mT
  have hlenT_eq : accT.length = 26 + (appendAffineTerms Ly 0 25 26).length := by
    simpa [accT, hlenT0] using hlenT
  -- Prove LpPreludeInv accT from appendAffineTerms only pushing onto accT0
  -- Even simpler: prove a tiny lemma that `FoldI` preserves prefix `LpPreludeInv`!
  have hfold_pres : ∀ (l : List (OxI.NNode 6)) (a a' : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI l a = some a' → ∃ p, a' = p ++ a := by
    intro l
    induction l with
    | nil => intro a a' h; injection h with heq; subst heq; exact ⟨[], rfl⟩
    | cons nd rest ih =>
      intro a a' h; simp only [FoldI] at h
      cases hst : evalLpFunI a nd with
      | none => rw [hst] at h; cases h
      | some v =>
        rw [hst] at h
        obtain ⟨p, hp⟩ := ih (v :: a) a' h
        exact ⟨p ++ [v], by simp [hp, List.append_assoc]⟩
  obtain ⟨pT, hpT⟩ := hfold_pres _ accT0 accT hfTAff
  have hinvT : LpPreludeInv accT := by rw [hpT]; exact hinvT0.append pT
  set tIdx := 25 + (appendAffineTerms Ly 0 25 26).length
  set b := 26 + (appendAffineTerms Ly 0 25 26).length
  have hgetT : idxGetG accT tIdx = some fT := by
    have heq : tIdx = mT.length := by
      have : (fT :: mT).length = b := hlenT_eq
      simp only [List.length_cons] at this; omega
    rw [heq]; exact idxGetG_cons_top fT mT
  -- Fold the 20-node degree-11 Horner polynomial `bPoly`
  refine ⟨accT, fT, fold_append_chain (fold_append_chain hf0 hfT0) hfTAff, hlenT_eq, hinvT,
    hgetT, fun x => ?_⟩
  rw [hfT_eq x]
  simp only [Nat.zero_le, ↓reduceIte, fT0]
  ring

theorem fold_mkCosElimNodes (dihSlot : Fin 3) (negSign : Bool) (Lc0 : OxI.QR) (Ly : Fin 6 → OxI.QR)
    (remQ u0 u1 u2 u3 v0 v1 v2 v3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3)
      [] = some (ff :: fs) ∧
      (∀ x, ff x = cosElimTarget dihSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ))
        (qrToQ remQ : ℝ) x) := by
  obtain ⟨accT, fT, hfAffine, hlenT_eq, hinvT, hgetT, hfTx⟩ := fold_cosAffinePrefix Lc0 Ly
  let tIdx := 25 + (appendAffineTerms Ly 0 25 26).length
  let b := 26 + (appendAffineTerms Ly 0 25 26).length
  have hlen : accT.length = b := hlenT_eq
  have hq11 : (qrToQ ⟨1, 39916799⟩ : ℝ) = 1 / 39916800 := by norm_num [qrToQ_def]
  have hq9 : (qrToQ ⟨-1, 362879⟩ : ℝ) = -1 / 362880 := by norm_num [qrToQ_def]
  have hq7 : (qrToQ ⟨1, 5039⟩ : ℝ) = 1 / 5040 := by norm_num [qrToQ_def]
  have hq5 : (qrToQ ⟨-1, 119⟩ : ℝ) = -1 / 120 := by norm_num [qrToQ_def]
  have hq3 : (qrToQ ⟨1, 5⟩ : ℝ) = 1 / 6 := by norm_num [qrToQ_def]
  have hq1 : (qrToQ ⟨-1, 0⟩ : ℝ) = -1 := by norm_num [qrToQ_def]
  obtain ⟨p0, h_p0⟩ := opaque_fn (fun x => fT x * fT x)
  obtain ⟨p1, h_p1⟩ := opaque_fn (fun _ => (qrToQ ⟨1, 39916799⟩ : ℝ))
  obtain ⟨p2, h_p2⟩ := opaque_fn (fun x => p0 x * p1 x)
  obtain ⟨p3, h_p3⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 362879⟩ : ℝ))
  obtain ⟨p4, h_p4⟩ := opaque_fn (fun x => p3 x + p2 x)
  obtain ⟨p5, h_p5⟩ := opaque_fn (fun x => p0 x * p4 x)
  obtain ⟨p6, h_p6⟩ := opaque_fn (fun _ => (qrToQ ⟨1, 5039⟩ : ℝ))
  obtain ⟨p7, h_p7⟩ := opaque_fn (fun x => p6 x + p5 x)
  obtain ⟨p8, h_p8⟩ := opaque_fn (fun x => p0 x * p7 x)
  obtain ⟨p9, h_p9⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 119⟩ : ℝ))
  obtain ⟨p10, h_p10⟩ := opaque_fn (fun x => p9 x + p8 x)
  obtain ⟨p11, h_p11⟩ := opaque_fn (fun x => p0 x * p10 x)
  obtain ⟨p12, h_p12⟩ := opaque_fn (fun _ => (qrToQ ⟨1, 5⟩ : ℝ))
  obtain ⟨p13, h_p13⟩ := opaque_fn (fun x => p12 x + p11 x)
  obtain ⟨p14, h_p14⟩ := opaque_fn (fun x => p0 x * p13 x)
  obtain ⟨p15, h_p15⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 0⟩ : ℝ))
  obtain ⟨p16, h_p16⟩ := opaque_fn (fun x => p15 x + p14 x)
  obtain ⟨p17, h_p17⟩ := opaque_fn (fun x => fT x * p16 x)
  obtain ⟨p18, h_p18⟩ := opaque_fn (fun _ => (qrToQ remQ : ℝ))
  set p19 : (Fin 6 → ℝ) → ℝ := if negSign then fun x => p17 x + p18 x else fun x => p17 x - p18 x
  set mPoly : List ((Fin 6 → ℝ) → ℝ) := [p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8,
    p7, p6, p5, p4, p3, p2, p1, p0]
  have hfPoly : FoldI evalLpFunI
      [mk2 4 tIdx tIdx, mkc ⟨1, 39916799⟩, mk2 4 b (b+1), mkc ⟨-1, 362879⟩, mk2 2 (b+3) (b+2),
       mk2 4 b (b+4), mkc ⟨1, 5039⟩, mk2 2 (b+6) (b+5), mk2 4 b (b+7), mkc ⟨-1, 119⟩,
       mk2 2 (b+9) (b+8), mk2 4 b (b+10), mkc ⟨1, 5⟩, mk2 2 (b+12) (b+11), mk2 4 b (b+13),
       mkc ⟨-1, 0⟩, mk2 2 (b+15) (b+14), mk2 4 tIdx (b+16), mkc remQ,
       if negSign then mk2 2 (b+17) (b+18) else mk2 3 (b+17) (b+18)] accT =
      some (mPoly ++ accT) := by
    have hdT : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ accT) (b + q.length) = some f := fun f q _ hm => by
          rw [← hlen]
          exact get_head_lp f q accT hm
    have stT : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ accT) (b + q.length) = some f := fun f p q _ hm => by
          rw [← hlen]
          exact get_in_m_lp p q accT f hm
    have e0 : evalLpFunI accT (mk2 4 tIdx tIdx) = some p0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hgetT]
      rw [h_p0]
    have e2 : evalLpFunI ([p1, p0] ++ accT) (mk2 4 b (b+1)) = some p2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+1 = b + [p0].length from rfl, hdT p1 _, show b = b + [].length from rfl, stT p0
        [p1] []]
      rw [h_p2]
    have e4 : evalLpFunI ([p3, p2, p1, p0] ++ accT) (mk2 2 (b+3) (b+2)) = some p4 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+3 = b + [p2, p1, p0].length from rfl, hdT p3 _, show b+2 = b + [p1, p0].length
        from rfl, stT p2 [p3] _]
      rw [h_p4]
    have e5 : evalLpFunI ([p4, p3, p2, p1, p0] ++ accT) (mk2 4 b (b+4)) = some p5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+4 = b + [p3, p2, p1, p0].length from rfl, hdT p4 _, show b = b + [].length from
        rfl, stT p0 [p4, p3, p2, p1] []]
      rw [h_p5]
    have e7 : evalLpFunI ([p6, p5, p4, p3, p2, p1, p0] ++ accT) (mk2 2 (b+6) (b+5)) = some p7 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b + [p5, p4, p3, p2, p1, p0].length
      from rfl, hdT p6 _, show b+5 = b + [p4, p3, p2, p1, p0].length from rfl, stT p5 [p6] _]; rw
      [h_p7]
    have e8 : evalLpFunI ([p7, p6, p5, p4, p3, p2, p1, p0] ++ accT) (mk2 4 b (b+7)) = some p8 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+7 = b + [p6, p5, p4, p3, p2, p1, p0].length
      from rfl, hdT p7 _, show b = b + [].length from rfl, stT p0 [p7, p6, p5, p4, p3, p2, p1] []];
      rw [h_p8]
    have e10 : evalLpFunI ([p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ accT) (mk2 2 (b+9) (b+8)) =
      some p10 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+9 = b + [p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, hdT p9 _, show b+8 =
        b + [p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, stT p8 [p9] _]
      rw [h_p10]
    have e11 : evalLpFunI ([p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ accT) (mk2 4 b (b+10)) =
      some p11 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+10 = b + [p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, hdT p10 _, show
        b = b + [].length from rfl, stT p0 [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1] []]
      rw [h_p11]
    have e13 : evalLpFunI ([p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ accT) (mk2 2
      (b+12) (b+11)) = some p13 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+12 = b + [p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, hdT
        p12 _, show b+11 = b + [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, stT
        p11 [p12] _]
      rw [h_p13]
    have e14 : evalLpFunI ([p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ accT)
      (mk2 4 b (b+13)) = some p14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+13 = b + [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl,
        hdT p13 _, show b = b + [].length from rfl, stT p0 [p13, p12, p11, p10, p9, p8, p7, p6, p5,
        p4, p3, p2, p1] []]
      rw [h_p14]
    have e16 : evalLpFunI ([p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++
      accT) (mk2 2 (b+15) (b+14)) = some p16 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+15 = b + [p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length
        from rfl, hdT p15 _, show b+14 = b + [p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2,
        p1, p0].length from rfl, stT p14 [p15] _]
      rw [h_p16]
    have e17 : evalLpFunI ([p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
      p0] ++ accT) (mk2 4 tIdx (b+16)) = some p17 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append _ accT tIdx (by rw [hlenT_eq]; simp [tIdx]), hgetT,
          show b+16 = b + [p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
            p0].length from rfl, hdT p16 _]; rw [h_p17]
    have e19 : evalLpFunI ([p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3,
      p2, p1, p0] ++ accT)
        (if negSign then mk2 2 (b+17) (b+18) else mk2 3 (b+17) (b+18)) = some p19 := by
      cases negSign <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLpFunI, evalLpFun, mk2, p19]
        rw [show b+17 = b + [p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
          p0].length from rfl,
            stT p17 [p18] _, show b+18 = b + [p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7,
              p6, p5, p4, p3, p2, p1, p0].length from rfl, hdT p18 _]
    exact fold_cons_eq e0 (fold_cons_eq (by rw [h_p1]; rfl) (fold_cons_eq e2
        (fold_cons_eq (by rw [h_p3]; rfl) (fold_cons_eq e4
      (fold_cons_eq e5 (fold_cons_eq (by rw [h_p6]; rfl) (fold_cons_eq e7 (fold_cons_eq e8
        (fold_cons_eq (by rw [h_p9]; rfl)
      (fold_cons_eq e10 (fold_cons_eq e11 (fold_cons_eq (by rw [h_p12]; rfl) (fold_cons_eq e13
        (fold_cons_eq e14
      (fold_cons_eq (by rw [h_p15]; rfl) (fold_cons_eq e16 (fold_cons_eq e17
        (fold_cons_eq (by rw [h_p18]; rfl) (fold_cons_eq e19 rfl)))))))))))))))))))
  set accP := mPoly ++ accT
  have hinvP : LpPreludeInv accP := hinvT.append mPoly
  have hlenP : accP.length = b + 20 := by
    simp only [accP, mPoly, List.length_append, List.length_cons, List.length_nil, hlen]
    omega
  have hgetCos : idxGetG accP (b + 19) = some p19 := by
    rw [show b + 19 = accT.length + [p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6,
      p5, p4, p3, p2, p1, p0].length from by rw [hlenT_eq]; rfl]
    exact get_head_lp p19 _ accT
  have hcos_tail :=
    fold_cosElimTail b negSign p19 accP u0 u1 u2 u3 v0 v1 v2 v3 hlenP hinvP hgetCos
  have hp19_eq : ∀ x, p19 x =
      if negSign then negSinPoly11 ((qrToQ Lc0 : ℝ) + (∑ i : Fin 6, x i * (qrToQ (Ly i) : ℝ)) -
        Real.pi / 2) + (qrToQ remQ : ℝ)
      else negSinPoly11 ((qrToQ Lc0 : ℝ) + (∑ i : Fin 6, x i * (qrToQ (Ly i) : ℝ)) - Real.pi / 2) -
        (qrToQ remQ : ℝ) := by
    intro x
    have hp17x : p17 x = negSinPoly11 (fT x) := by
      unfold negSinPoly11
      simp only [h_p17, h_p16, h_p15, h_p14, h_p13, h_p12, h_p11, h_p10, h_p9, h_p8, h_p7, h_p6,
        h_p5, h_p4, h_p3, h_p2, h_p1, h_p0,
        hq11, hq9, hq7, hq5, hq3, hq1]
    cases negSign <;> simp [p19, h_p18, hp17x, hfTx x]
  have hpre : FoldI evalLpFunI (lpPreludeNodes ++ [mkc Lc0, mk2 3 24 17] ++ appendAffineTerms Ly 0
    25 26 ++
      [mk2 4 tIdx tIdx, mkc ⟨1, 39916799⟩, mk2 4 b (b+1), mkc ⟨-1, 362879⟩, mk2 2 (b+3) (b+2),
       mk2 4 b (b+4), mkc ⟨1, 5039⟩, mk2 2 (b+6) (b+5), mk2 4 b (b+7), mkc ⟨-1, 119⟩,
       mk2 2 (b+9) (b+8), mk2 4 b (b+10), mkc ⟨1, 5⟩, mk2 2 (b+12) (b+11), mk2 4 b (b+13),
       mkc ⟨-1, 0⟩, mk2 2 (b+15) (b+14), mk2 4 tIdx (b+16), mkc remQ,
       if negSign then mk2 2 (b+17) (b+18) else mk2 3 (b+17) (b+18)]) [] = some accP := by
    have hraw := fold_append_chain hfAffine hfPoly
    simp only [List.append_assoc] at hraw ⊢
    exact hraw
  fin_cases dihSlot
  · obtain ⟨ff, fs, htl, hff⟩ := hcos_tail 0 1 2 3 4 5 (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpre htl
      unfold mkCosElimNodes dihSlotPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x, hp19_eq x]; cases negSign <;> simp [cosElimTarget]
  · obtain ⟨ff, fs, htl, hff⟩ := hcos_tail 1 0 2 4 3 5 (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpre htl
      unfold mkCosElimNodes dihSlotPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x, hp19_eq x]; cases negSign <;> simp [cosElimTarget]
  · obtain ⟨ff, fs, htl, hff⟩ := hcos_tail 2 0 1 5 3 4 (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpre htl
      unfold mkCosElimNodes dihSlotPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x, hp19_eq x]; cases negSign <;> simp [cosElimTarget]

end Kepler.Nli.Engines.LpCompact
