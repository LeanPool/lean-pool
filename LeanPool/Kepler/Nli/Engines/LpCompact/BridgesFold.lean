/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.Bridges

/-!
# Bridges Fold

Kepler.Nli.Engines.LpCompact.BridgesFold — Split DAG Fold Soundness for `LpCompact`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)


/-! ### DAG 2: `mkDirtyDerivNodes` (1-`atan`, 1-`sqrt` dirty `y1/y2/y3`) -/

/-- Signed value of the uneliminated derivative expression in the selected edge slot. -/
noncomputable def dirtyDerivTarget (kDirty : Fin 3) (negate : Bool) (a : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let raw := dirtyDerivSlot kDirty a (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  if negate then -raw else raw


private def dirtySideNodes (i1 i2 i3 i4 : Fin 6) (base derivative incoming : Nat) :
    List (OxI.NNode 6) :=
  [mk2 5 i2.val 0, mk2 4 i1.val base, mk2 3 (6 + i2.val) (6 + i3.val),
    mk2 2 (base + 2) (6 + i4.val), mk2 3 12 (base + 3),
    mk2 4 derivative incoming, mk2 2 (base + 4) (base + 5), mk2 4 (base + 1) (base + 6)]

private theorem fold_dirtySide (i1 i2 i3 i4 : Fin 6)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) (derivative incoming : Nat)
    (hderivative : derivative < acc.length) (hincoming : incoming < acc.length)
    (df input : (Fin 6 → ℝ) → ℝ) (hdf : idxGetG acc derivative = some df)
    (hinput : idxGetG acc incoming = some input) :
    ∃ f more, FoldI evalLpFunI (dirtySideNodes i1 i2 i3 i4 acc.length derivative incoming) acc =
      some ((f :: more) ++ acc) ∧ more.length = 7 ∧
      ∀ x, f x = (x i1 * (x i2)⁻¹) *
        (-(x i2 * x i2 - x i3 * x i3 + x i4 * x i4) + df x * input x) := by
  let f0 : (Fin 6 → ℝ) → ℝ := fun x => (x i2)⁻¹
  let f1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * f0 x
  let f2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 - x i3 * x i3
  let f3 : (Fin 6 → ℝ) → ℝ := fun x => f2 x + x i4 * x i4
  let f4 : (Fin 6 → ℝ) → ℝ := fun x => 0 - f3 x
  let f5 : (Fin 6 → ℝ) → ℝ := fun x => df x * input x
  let f6 : (Fin 6 → ℝ) → ℝ := fun x => f4 x + f5 x
  let f7 : (Fin 6 → ℝ) → ℝ := fun x => f1 x * f6 x
  have hlen := hinv.hlen51
  have step0 : evalLpFunI acc (mk2 5 i2.val 0) = some f0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hinv.hy i2]
  have step1 : evalLpFunI ([f0] ++ acc) (mk2 4 i1.val acc.length) = some f1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [f0] acc _ (by omega), hinv.hy i1,
      show acc.length = acc.length + [].length from rfl, get_head_lp f0 [] acc]
  have step2 : evalLpFunI ([f1, f0] ++ acc) (mk2 3 (6 + i2.val) (6 + i3.val)) = some f2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [f1, f0] acc _ (by omega), hinv.hx i2,
      idxGetG_append [f1, f0] acc _ (by omega), hinv.hx i3]
  have step3 : evalLpFunI ([f2, f1, f0] ++ acc)
      (mk2 2 (acc.length + 2) (6 + i4.val)) = some f3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show acc.length + 2 = acc.length + [f1, f0].length from rfl,
      get_head_lp f2 [f1, f0] acc, idxGetG_append [f2, f1, f0] acc _ (by omega), hinv.hx i4]
  have step4 : evalLpFunI ([f3, f2, f1, f0] ++ acc) (mk2 3 12 (acc.length + 3)) = some f4 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [f3, f2, f1, f0] acc _ (by omega), hinv.hc0,
      show acc.length + 3 = acc.length + [f2, f1, f0].length from rfl, get_head_lp f3 _ acc]
  have step5 : evalLpFunI ([f4, f3, f2, f1, f0] ++ acc) (mk2 4 derivative incoming) = some f5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [f4, f3, f2, f1, f0] acc _ hderivative, hdf,
      idxGetG_append [f4, f3, f2, f1, f0] acc _ hincoming, hinput]
  have step6 : evalLpFunI ([f5, f4, f3, f2, f1, f0] ++ acc)
      (mk2 2 (acc.length + 4) (acc.length + 5)) = some f6 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show acc.length + 4 = acc.length + [f3, f2, f1, f0].length from rfl,
      get_in_m_lp [f5] [f3, f2, f1, f0] acc f4,
      show acc.length + 5 = acc.length + [f4, f3, f2, f1, f0].length from rfl, get_head_lp f5 _ acc]
  have step7 : evalLpFunI ([f6, f5, f4, f3, f2, f1, f0] ++ acc)
      (mk2 4 (acc.length + 1) (acc.length + 6)) = some f7 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show acc.length + 1 = acc.length + [f0].length from rfl,
      get_in_m_lp [f6, f5, f4, f3, f2] [f0] acc f1,
      show acc.length + 6 = acc.length + [f5, f4, f3, f2, f1, f0].length from rfl,
      get_head_lp f6 _ acc]
  refine ⟨f7, [f6, f5, f4, f3, f2, f1, f0], ?_, rfl, fun x => ?_⟩
  · exact fold_cons_eq step0 (fold_cons_eq step1 (fold_cons_eq step2 (fold_cons_eq step3
      (fold_cons_eq step4 (fold_cons_eq step5 (fold_cons_eq step6 (fold_cons_eq step7 rfl)))))))
  · dsimp only [f7, f6, f5, f4, f3, f2, f1, f0]
    rw [zero_sub]

private theorem fold_dirtyGBlock_headFold (i1 i2 i3 i4 i5 i6 : Fin 6) (b : ℕ)
    (accD43 : List ((Fin 6 → ℝ) → ℝ)) (hinvD43 : LpDeltaInv accD43)
    (hb4_eq : accD43.length = b + 1 + 12 + 2 + 27) (finv1 finv2 fd41 : (Fin 6 → ℝ) → ℝ)
    (hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1)
    (hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2)
    (hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41) :
    let b4 : ℕ := b + 1 + 12 + 2 + 27
    ∀ (_hb4_ge : 51 ≤ b4),
    ∀ (_hgo : ∀ (m : List ((Fin 6 → ℝ) → ℝ)),
          ∀ idx < b4, idxGetG (m ++ accD43) idx = idxGetG accD43 idx),
    ∀ (_hgx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
          idxGetG (m ++ accD43) (6 + ↑j) = some fun x ↦ x j * x j),
    let X1 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i1 * x i1
    let X2 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i2 * x i2
    let X3 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i3 * x i3
    let X4 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i4 * x i4
    let X5 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i5 * x i5
    let X6 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i6 * x i6
    ∀ (g0 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g0 : g0 = fun x ↦ X1 x * 3),
    ∀ (g1 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g1 : g1 = fun x ↦ X4 x * 3),
    ∀ (g2 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g2 : g2 = fun x ↦ sumX x - g0 x),
    ∀ (g3 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g3 : g3 = fun x ↦ g2 x - g1 x),
    ∀ (g4 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g4 : g4 = fun x ↦ 0 - g3 x),
    ∀ (g5 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g5 : g5 = fun x ↦ X2 x + X6 x),
    ∀ (g6 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g6 : g6 = fun x ↦ g5 x - X1 x),
    ∀ (g7 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g7 : g7 = fun x ↦ g6 x * finv1 x),
    ∀ (g8 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g8 : g8 = fun x ↦ X3 x + X5 x),
    ∀ (g9 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g9 : g9 = fun x ↦ g8 x - X1 x),
    ∀ (g10 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g10 : g10 = fun x ↦ g9 x * finv2 x),
    ∀ (g11 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g11 : g11 = fun x ↦ g7 x + g10 x),
    ∀ (g12 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g12 : g12 = fun x ↦ fd41 x * g11 x),
    ∀ (g13 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_g13 : g13 = fun x ↦ g4 x + g12 x),
    let headValues : List ((Fin 6 → ℝ) → ℝ) := [g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3,
      g2, g1, g0]
    FoldI evalLpFunI
        [mk2 4 (6 + ↑i1) 15, mk2 4 (6 + ↑i4) 15, mk2 3 49 b4, mk2 3 (b4 + 2) (b4 + 1),
          mk2 3 12 (b4 + 3), mk2 2 (6 + ↑i2) (6 + ↑i6), mk2 3 (b4 + 5) (6 + ↑i1),
          mk2 4 (b4 + 6) (b + 1 + 12), mk2 2 (6 + ↑i3) (6 + ↑i5), mk2 3 (b4 + 8) (6 + ↑i1),
          mk2 4 (b4 + 9) (b + 1 + 12 + 1), mk2 2 (b4 + 7) (b4 + 10),
          mk2 4 (b + 1 + 12 + 2 + 8) (b4 + 11), mk2 2 (b4 + 4) (b4 + 12)]
        accD43 =
      some (headValues ++ accD43) := by
  intro b4 hb4_ge hgo hgx X1 X2 X3 X4 X5 X6 g0 h_g0 g1 h_g1 g2 h_g2 g3 h_g3 g4 h_g4 g5 h_g5 g6
    h_g6 g7 h_g7 g8 h_g8 g9 h_g9 g10 h_g10 g11 h_g11 g12 h_g12 g13 h_g13 headValues
  have step : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) →
      idxGetG (m ++ accD43) (b4 + q.length) = some f := fun f p q _ hm => by
    rw [show b4 = accD43.length from hb4_eq.symm]; exact get_in_m_lp p q accD43 f hm
  have hd : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) →
      idxGetG (m ++ accD43) (b4 + q.length) = some f := fun f q _ hm => by
    rw [show b4 = accD43.length from hb4_eq.symm]; exact get_head_lp f q accD43 hm
  have c0 : evalLpFunI accD43 (mk2 4 (6 + i1.val) 15) = some g0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hinvD43.hx i1, hinvD43.hc3]
    rw [h_g0]
  have c1 : evalLpFunI ([g0] ++ accD43) (mk2 4 (6 + i4.val) 15) = some g1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hgx _ i4, hgo _ 15 (by omega), hinvD43.hc3]
    rw [h_g1]
  have c2 : evalLpFunI ([g1, g0] ++ accD43) (mk2 3 49 b4) = some g2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hgo _ 49 (by omega), hinvD43.hS, show b4 = b4 + [].length from rfl, step g0 [g1] []]
    rw [h_g2]
  have c3 : evalLpFunI ([g2, g1, g0] ++ accD43) (mk2 3 (b4+2) (b4+1)) = some g3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+2 = b4 + [g1, g0].length from rfl, hd g2 _, show b4+1 = b4 + [g0].length from
      rfl, step g1 [g2] [g0]]
    rw [h_g3]
  have c4 : evalLpFunI ([g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+3)) = some g4 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+3 = b4 + [g2, g1, g0].length from rfl, hd g3 _]
    rw [h_g4]
  have c5 : evalLpFunI ([g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (6 + i2.val) (6 + i6.val)) = some
    g5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hgx _ i2, hgx _ i6]
    rw [h_g5]
  have c6 : evalLpFunI ([g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (b4+5) (6 + i1.val)) = some g6
    := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+5 = b4 + [g4, g3, g2, g1, g0].length from rfl, hd g5 _, hgx _ i1]
    rw [h_g6]
  have c7 : evalLpFunI ([g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+6) (b + 1 + 12)) = some
    g7 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+6 = b4 + [g5, g4, g3, g2, g1, g0].length from rfl, hd g6 _, hgo _ _ (by omega),
      hget_inv1]
    rw [h_g7]
  have c8 : evalLpFunI ([g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (6 + i3.val) (6 +
    i5.val)) = some g8 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hgx _ i3, hgx _ i5]
    rw [h_g8]
  have c9 : evalLpFunI ([g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (b4+8) (6 +
    i1.val)) = some g9 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+8 = b4 + [g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g8 _, hgx _ i1]
    rw [h_g9]
  have c10 : evalLpFunI ([g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+9) (b + 1
    + 12 + 1)) = some g10 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+9 = b4 + [g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g9 _, hgo _ _
      (by omega), hget_inv2]
    rw [h_g10]
  have c11 : evalLpFunI ([g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+7)
    (b4+10)) = some g11 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+7 = b4 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g10, g9, g8] _,
      show b4+10 = b4 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g10 _]
    rw [h_g11]
  have c12 : evalLpFunI ([g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b +
    1 + 12 + 2 + 8) (b4+11)) = some g12 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hgo _ _ (by omega), hget_d41, show b4+11 = b4 + [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1,
      g0].length from rfl, hd g11 _]
    rw [h_g12]
  have c13 : evalLpFunI ([g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2
    (b4+4) (b4+12)) = some g13 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+4 = b4 + [g3, g2, g1, g0].length from rfl, step g4 [g12, g11, g10, g9, g8, g7,
      g6, g5] _, show b4+12 = b4 + [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from
      rfl, hd g12 _]
    rw [h_g13]
  exact fold_cons_eq c0 (fold_cons_eq c1 (fold_cons_eq c2 (fold_cons_eq c3 (fold_cons_eq c4
    (fold_cons_eq c5 (fold_cons_eq c6 (fold_cons_eq c7 (fold_cons_eq c8 (fold_cons_eq c9
    (fold_cons_eq c10 (fold_cons_eq c11 (fold_cons_eq c12 (fold_cons_eq c13 rfl)))))))))))))

private theorem fold_dirtyGBlock (i1 i2 i3 i4 i5 i6 : Fin 6) (b : Nat)
    (accD43 : List ((Fin 6 → ℝ) → ℝ)) (hinvD43 : LpDeltaInv accD43)
    (hb4_eq : accD43.length = b + 1 + 12 + 2 + 27)
    (finv1 finv2 fd41 fd42 fd43 : (Fin 6 → ℝ) → ℝ)
    (hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1)
    (hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2)
    (hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41)
    (hget_d42 : idxGetG accD43 (b + 1 + 12 + 2 + 17) = some fd42)
    (hget_d43 : idxGetG accD43 (b + 1 + 12 + 2 + 26) = some fd43) :
    let b4 := b + 1 + 12 + 2 + 27
    ∃ (g13 g21 g29 : (Fin 6 → ℝ) → ℝ) (mG : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
         mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
         mk2 4 (b4+6) (b + 1 + 12), mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
         mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2 (b4+7) (b4+10), mk2 4 (b + 1 + 12 + 2 + 8) (b4+11),
         mk2 2 (b4+4) (b4+12), mk2 5 i2.val 0, mk2 4 i1.val (b4+14), mk2 3 (6 + i2.val) (6 +
           i3.val),
         mk2 2 (b4+16) (6 + i4.val), mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7),
         mk2 2 (b4+18) (b4+19), mk2 4 (b4+15) (b4+20), mk2 5 i3.val 0, mk2 4 i1.val (b4+22),
         mk2 3 (6 + i3.val) (6 + i2.val), mk2 2 (b4+24) (6 + i4.val), mk2 3 12 (b4+25),
         mk2 4 (b + 1 + 12 + 2 + 26) (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] accD43 =
        some (mG ++ accD43) ∧
      mG.length = 30 ∧
      idxGetG (mG ++ accD43) (b4 + 13) = some g13 ∧
      idxGetG (mG ++ accD43) (b4 + 21) = some g21 ∧
      idxGetG (mG ++ accD43) (b4 + 29) = some g29 ∧
      (∀ x,
        let X1 := x i1 * x i1; let X2 := x i2 * x i2; let X3 := x i3 * x i3
        let X4 := x i4 * x i4; let X5 := x i5 * x i5; let X6 := x i6 * x i6
        g13 x = -(sumX x - X1 * 3 - X4 * 3) + fd41 x * ((X2 + X6 - X1) * finv1 x + (X3 + X5 - X1) *
          finv2 x) ∧
        g21 x = (x i1 * (x i2)⁻¹) * (-(X2 - X3 + X4) + fd42 x * ((X2 + X6 - X1) * finv1 x)) ∧
        g29 x = (x i1 * (x i3)⁻¹) * (-(X3 - X2 + X4) + fd43 x * ((X3 + X5 - X1) * finv2 x))) := by
  intro b4
  have hb4_ge : 51 ≤ b4 := by dsimp only [b4]; rw [← hb4_eq]; exact hinvD43.hlen51
  have hgo : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b4 →
      idxGetG (m ++ accD43) idx = idxGetG accD43 idx := fun m idx hi =>
    idxGetG_append m accD43 idx (by rw [hb4_eq]; exact hi)
  have hgx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ accD43) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
    rw [hgo m (6 + j.val) (by omega)]; exact hinvD43.hx j
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
  obtain ⟨g0, h_g0⟩ := opaque_fn (fun x => X1 x * 3)
  obtain ⟨g1, h_g1⟩ := opaque_fn (fun x => X4 x * 3)
  obtain ⟨g2, h_g2⟩ := opaque_fn (fun x => sumX x - g0 x)
  obtain ⟨g3, h_g3⟩ := opaque_fn (fun x => g2 x - g1 x)
  obtain ⟨g4, h_g4⟩ := opaque_fn (fun x => 0 - g3 x)
  obtain ⟨g5, h_g5⟩ := opaque_fn (fun x => X2 x + X6 x)
  obtain ⟨g6, h_g6⟩ := opaque_fn (fun x => g5 x - X1 x)
  obtain ⟨g7, h_g7⟩ := opaque_fn (fun x => g6 x * finv1 x)
  obtain ⟨g8, h_g8⟩ := opaque_fn (fun x => X3 x + X5 x)
  obtain ⟨g9, h_g9⟩ := opaque_fn (fun x => g8 x - X1 x)
  obtain ⟨g10, h_g10⟩ := opaque_fn (fun x => g9 x * finv2 x)
  obtain ⟨g11, h_g11⟩ := opaque_fn (fun x => g7 x + g10 x)
  obtain ⟨g12, h_g12⟩ := opaque_fn (fun x => fd41 x * g11 x)
  obtain ⟨g13, h_g13⟩ := opaque_fn (fun x => g4 x + g12 x)
  let headValues := [g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0]
  have headFold : FoldI evalLpFunI
      [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
       mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
       mk2 4 (b4+6) (b + 1 + 12), mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
       mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2 (b4+7) (b4+10), mk2 4 (b + 1 + 12 + 2 + 8) (b4+11),
       mk2 2 (b4+4) (b4+12)] accD43 = some (headValues ++ accD43) := by
    exact fold_dirtyGBlock_headFold i1 i2 i3 i4 i5 i6 b accD43 hinvD43 hb4_eq finv1 finv2 fd41
      hget_inv1 hget_inv2 hget_d41 hb4_ge hgo hgx g0 h_g0 g1 h_g1 g2 h_g2 g3 h_g3 g4 h_g4 g5 h_g5
      g6 h_g6 g7 h_g7 g8 h_g8 g9 h_g9 g10 h_g10 g11 h_g11 g12 h_g12 g13 h_g13
  let firstAcc := headValues ++ accD43
  have hb4_len : accD43.length = b4 := hb4_eq
  have hFirst : firstAcc.length = b4 + 14 := by
    rw [show firstAcc = headValues ++ accD43 from rfl, List.length_append, hb4_len]
    change 14 + b4 = b4 + 14
    omega
  have hFirstInv : LpDeltaInv firstAcc := hinvD43.append headValues
  have hd42 : idxGetG firstAcc (b + 1 + 12 + 2 + 17) = some fd42 := by
    rw [idxGetG_append headValues accD43 _ (by omega), hget_d42]
  have hg7 : idxGetG firstAcc (b4 + 7) = some g7 := by
    rw [show b4 + 7 = accD43.length + [g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; rfl]
    exact get_in_m_lp [g13, g12, g11, g10, g9, g8] _ accD43 g7
  have hg10 : idxGetG firstAcc (b4 + 10) = some g10 := by
    rw [show b4 + 10 = accD43.length + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by
      rw [hb4_eq]
      rfl]
    exact get_in_m_lp [g13, g12, g11] _ accD43 g10
  obtain ⟨g21, side1, sideFold1, hSide1, hG21⟩ :=
    fold_dirtySide i1 i2 i3 i4 firstAcc hFirstInv _ _ (by rw [hFirst]; omega)
      (by omega) fd42 g7 hd42 hg7
  let secondAcc := (g21 :: side1) ++ firstAcc
  have hSecond : secondAcc.length = b4 + 22 := by
    simp only [secondAcc, List.length_append, List.length_cons, hSide1, hFirst]
    omega
  have hd43 : idxGetG secondAcc (b + 1 + 12 + 2 + 26) = some fd43 := by
    rw [idxGetG_append (g21 :: side1) firstAcc _ (by rw [hFirst]; omega),
      idxGetG_append headValues accD43 _ (by omega), hget_d43]
  have hg10' : idxGetG secondAcc (b4 + 10) = some g10 := by
    rw [idxGetG_append (g21 :: side1) firstAcc _ (by omega), hg10]
  obtain ⟨g29, side2, sideFold2, hSide2, hG29⟩ :=
    fold_dirtySide i1 i3 i2 i4 secondAcc (hFirstInv.append (g21 :: side1)) _ _
      (by rw [hSecond]; omega) (by omega) fd43 g10 hd43 hg10'
  let allValues := (g29 :: side2) ++ (g21 :: side1) ++ headValues
  have side1Norm := sideFold1
  rw [hFirst] at side1Norm
  have side2Norm := sideFold2
  rw [hSecond] at side2Norm
  have fullFold := fold_append_chain (fold_append_chain headFold side1Norm) side2Norm
  refine ⟨g13, g21, g29, allValues, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · simpa only [allValues, secondAcc, firstAcc, dirtySideNodes, List.append_assoc, List.cons_append,
      List.nil_append, Nat.add_assoc, Nat.reduceAdd] using fullFold
  · simp [allValues, headValues, hSide1, hSide2]
  · rw [show allValues ++ accD43 = ((g29 :: side2) ++ (g21 :: side1)) ++ firstAcc by
      simp only [allValues, firstAcc, List.append_assoc],
      idxGetG_append _ firstAcc _ (by omega),
      show b4 + 13 = accD43.length + [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length
        from by rw [hb4_eq]; rfl]
    exact get_head_lp g13 _ accD43
  · rw [show allValues ++ accD43 = (g29 :: side2) ++ secondAcc by
      simp only [allValues, secondAcc, firstAcc, List.append_assoc],
      idxGetG_append _ secondAcc _ (by omega),
      show b4 + 21 = firstAcc.length + side1.length by omega]
    exact get_head_lp g21 side1 firstAcc
  · rw [show allValues ++ accD43 = (g29 :: side2) ++ secondAcc by
      simp only [allValues, secondAcc, firstAcc, List.append_assoc],
      show b4 + 29 = secondAcc.length + side2.length by omega]
    exact get_head_lp g29 side2 secondAcc
  · refine ⟨?_, ?_, ?_⟩
    · simp only [h_g13, h_g12, h_g11, h_g10, h_g9, h_g8, h_g7, h_g6, h_g5, h_g4, h_g3, h_g2, h_g1,
        h_g0, X1, X2, X3, X4, X5, X6]
      ring
    · rw [hG21 x]
      simp only [h_g7, h_g6, h_g5, X1, X2, X6]
    · rw [hG29 x]
      simp only [h_g10, h_g9, h_g8, X1, X3, X5]

private theorem fold_dirtyFinBlock (b b4 b7 : Nat) (e1 e2 e3 : Nat)
    (accA : List ((Fin 6 → ℝ) → ℝ)) (hinvA : LpDeltaInv accA)
    (hlenA : accA.length = b7) (hb_lt : b < b7)
    (fe1 fe2 fe3 g13 g21 g29 fAtan : (Fin 6 → ℝ) → ℝ)
    (he2_lt : e2 < b7) (he3_lt : e3 < b7)
    (hg21_lt : b4 + 21 < b7) (hg29_lt : b4 + 29 < b7)
    (hge1 : idxGetG accA e1 = some fe1) (hge2 : idxGetG accA e2 = some fe2) (hge3 : idxGetG accA e3
      = some fe3)
    (hget_g13 : idxGetG accA (b4 + 13) = some g13) (hget_g21 : idxGetG accA (b4 + 21) = some g21)
    (hget_g29 : idxGetG accA (b4 + 29) = some g29) (hget_atan : idxGetG accA b = some fAtan) :
    ∃ (t7 : (Fin 6 → ℝ) → ℝ) (mFin : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 4 e1 (b4 + 13), mk2 4 e2 (b4 + 21), mk2 2 b7 (b7+1),
         mk2 4 e3 (b4 + 29), mk2 2 (b7+2) (b7+3), mk2 5 45 0,
         mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] accA =
        some (t7 :: mFin ++ accA) ∧
      mFin.length = 7 ∧
      (∀ x, t7 x = fAtan x + (fe1 x * g13 x + fe2 x * g21 x + fe3 x * g29 x) * (Real.sqrt (deltaXY
        x))⁻¹) := by
  obtain ⟨t0, h_t0⟩ := opaque_fn (fun x => fe1 x * g13 x)
  obtain ⟨t1, h_t1⟩ := opaque_fn (fun x => fe2 x * g21 x)
  obtain ⟨t2, h_t2⟩ := opaque_fn (fun x => t0 x + t1 x)
  obtain ⟨t3, h_t3⟩ := opaque_fn (fun x => fe3 x * g29 x)
  obtain ⟨t4, h_t4⟩ := opaque_fn (fun x => t2 x + t3 x)
  obtain ⟨t5, h_t5⟩ := opaque_fn (fun x => (Real.sqrt (deltaXY x))⁻¹)
  obtain ⟨t6, h_t6⟩ := opaque_fn (fun x => t4 x * t5 x)
  obtain ⟨t7, h_t7⟩ := opaque_fn (fun x => fAtan x + t6 x)
  have ha_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b7 →
      idxGetG (m ++ accA) idx = idxGetG accA idx := fun m idx hi =>
    idxGetG_append m accA idx (by rw [hlenA]; exact hi)
  have hdA : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) →
      idxGetG (m ++ accA) (b7 + q.length) = some f := fun f q _ hm => by
        rw [← hlenA]
        exact get_head_lp f q accA hm
  have stA : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) →
      idxGetG (m ++ accA) (b7 + q.length) = some f := fun f p q _ hm => by
        rw [← hlenA]
        exact get_in_m_lp p q accA f hm
  have q0 : evalLpFunI accA (mk2 4 e1 (b4 + 13)) = some t0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hge1, hget_g13]; rw [h_t0]
  have q1 : evalLpFunI ([t0] ++ accA) (mk2 4 e2 (b4 + 21)) = some t1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ha_old _ _ he2_lt, hge2, ha_old _ _ hg21_lt, hget_g21]; rw [h_t1]
  have q2 : evalLpFunI ([t1, t0] ++ accA) (mk2 2 b7 (b7+1)) = some t2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b7+1 = b7 + [t0].length from rfl, hdA t1 [t0], show b7 = b7 + [].length from rfl, stA
      t0 [t1] []]; rw [h_t2]
  have q3 : evalLpFunI ([t2, t1, t0] ++ accA) (mk2 4 e3 (b4 + 29)) = some t3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ha_old _ _ he3_lt, hge3, ha_old _ _ hg29_lt, hget_g29]; rw [h_t3]
  have q4 : evalLpFunI ([t3, t2, t1, t0] ++ accA) (mk2 2 (b7+2) (b7+3)) = some t4 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b7+2 = b7 + [t1, t0].length from rfl, stA t2 [t3] [t1, t0], show b7+3 = b7 + [t2, t1,
      t0].length from rfl, hdA t3 _]; rw [h_t4]
  have q5 : evalLpFunI ([t4, t3, t2, t1, t0] ++ accA) (mk2 5 45 0) = some t5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ha_old _ 45 (by have h51 := hinvA.hlen51; rw [hlenA] at h51; omega), hinvA.hsqrtD]; rw
      [h_t5]
  have q6 : evalLpFunI ([t5, t4, t3, t2, t1, t0] ++ accA) (mk2 4 (b7+4) (b7+5)) = some t6 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b7+4 = b7 + [t3, t2, t1, t0].length from rfl, stA t4 [t5] _, show b7+5 = b7 + [t4, t3,
      t2, t1, t0].length from rfl, hdA t5 _]; rw [h_t6]
  have q7 : evalLpFunI ([t6, t5, t4, t3, t2, t1, t0] ++ accA) (mk2 2 b (b7+6)) = some t7 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ha_old _ b hb_lt, hget_atan, show b7+6 = b7 + [t5, t4, t3, t2, t1, t0].length from rfl, hdA
      t6 _]; rw [h_t7]
  refine ⟨t7, [t6, t5, t4, t3, t2, t1, t0],
    fold_cons_eq q0 (fold_cons_eq q1 (fold_cons_eq q2 (fold_cons_eq q3
      (fold_cons_eq q4 (fold_cons_eq q5 (fold_cons_eq q6 (fold_cons_eq q7 rfl))))))), rfl, fun x =>
        ?_⟩
  simp only [h_t7, h_t6, h_t5, h_t4, h_t3, h_t2, h_t1, h_t0]

private theorem fold_dirtyGeometry (i1 i2 i3 i4 i5 i6 : Fin 6) (b : Nat)
    (acc1 : List ((Fin 6 → ℝ) → ℝ)) (hinv1 : LpDeltaInv acc1) (hb1 : acc1.length = b + 1)
    (fAtan : (Fin 6 → ℝ) → ℝ) (hAtan1 : idxGetG acc1 b = some fAtan)
    (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 +
      x i5 * x i5 + x i6 * x i6 = sumX x) :
    ∃ accD43, FoldI evalLpFunI
        (upsBlock (6 + i1.val) (6 + i2.val) (6 + i6.val) (b + 1) ++
         upsBlock (6 + i1.val) (6 + i3.val) (6 + i5.val) (b + 1 + 6) ++
         [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] ++
         d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val) 49 (b
           + 1 + 12 + 2) ++
         d4Block (6 + i2.val) (6 + i3.val) (6 + i1.val) (6 + i5.val) (6 + i6.val) (6 + i4.val) 49 (b
           + 1 + 12 + 2 + 9) ++
         d4Block (6 + i3.val) (6 + i1.val) (6 + i2.val) (6 + i6.val) (6 + i4.val) (6 + i5.val) 49 (b
           + 1 + 12 + 2 + 18)) acc1 = some accD43
      ∧ LpDeltaInv accD43 ∧ accD43.length = b + 1 + 12 + 2 + 27 ∧
      idxGetG accD43 b = some fAtan ∧
      idxGetG accD43 (b + 1 + 12) =
        some (fun x => (upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6))⁻¹) ∧
      idxGetG accD43 (b + 1 + 12 + 1) =
        some (fun x => (upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5))⁻¹) ∧
      idxGetG accD43 (b + 1 + 12 + 2 + 8) =
        some (fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4)
          (x i5 * x i5) (x i6 * x i6)) ∧
      idxGetG accD43 (b + 1 + 12 + 2 + 17) =
        some (fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x i5)
          (x i6 * x i6) (x i4 * x i4)) ∧
      idxGetG accD43 (b + 1 + 12 + 2 + 26) =
        some (fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
          (x i4 * x i4) (x i5 * x i5)) := by
  have hbase51 : 51 ≤ acc1.length := hinv1.hlen51
  -- u126 and u135
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock i1 i2 i6 acc1 hinv1.toLpPreludeInv
  rw [hb1] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
  set accU1 := (fu1 :: mu1) ++ acc1
  have hinvU1 : LpDeltaInv accU1 := hinv1.append (fu1 :: mu1)
  have hlenU1 : accU1.length = b + 1 + 6 := by simp [accU1, hlu1, hb1]; omega
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock i1 i3 i5 accU1 hinvU1.toLpPreludeInv
  rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5)
  set accU2 := (fu2 :: mu2) ++ accU1
  have hinvU2 : LpDeltaInv accU2 := hinvU1.append (fu2 :: mu2)
  have hlenU2 : accU2.length = b + 1 + 12 := by simp [accU2, hlu2, hlenU1]; omega
  -- inv(u126), inv(u135)
  set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹
  set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2 x)⁻¹
  have hgu1 : idxGetG accU2 (b + 1 + 5) = some fu1 := by
    rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl,
        idxGetG_append (fu2 :: mu2) accU1 (b + 1 + 5) (by rw [hlenU1]; omega),
        show b + 1 + 5 = acc1.length + mu1.length from by rw [hb1, hlu1], get_head_lp fu1 mu1
          acc1]
  have hgu2 : idxGetG accU2 (b + 1 + 11) = some fu2 := by
    rw [show b + 1 + 11 = accU1.length + mu2.length from by rw [hlenU1, hlu2], get_head_lp fu2 mu2
      accU1]
  have hfinv : FoldI evalLpFunI [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] accU2 =
      some (finv2 :: finv1 :: accU2) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgu1]
    · simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_cons_old _ _ _ (by rw [hlenU2]; omega), hgu2]
  set accInv := finv2 :: finv1 :: accU2
  have hinvInv : LpDeltaInv accInv := hinvU2.append [finv2, finv1]
  have hlenInv : accInv.length = b + 1 + 12 + 2 := by simp [accInv, hlenU2]
  -- d4_1, d4_2, d4_3
  have hpermS2 : ∀ x : Fin 6 → ℝ, x i2 * x i2 + x i3 * x i3 + x i1 * x i1 + x i5 * x i5 + x i6 * x
    i6 + x i4 * x i4 = sumX x :=
    fun x => by linarith [hpermS x]
  have hpermS3 : ∀ x : Fin 6 → ℝ, x i3 * x i3 + x i1 * x i1 + x i2 * x i2 + x i6 * x i6 + x i4 * x
    i4 + x i5 * x i5 = sumX x :=
    fun x => by linarith [hpermS x]
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 49 accInv hinvInv.toLpPreludeInv
    hinvInv.hS (by have := hinvInv.hlen51; omega) hpermS
  rw [hlenInv] at hfd41
  set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 *
    x i4) (x i5 * x i5) (x i6 * x i6)
  set accD41 := (fd41 :: md41) ++ accInv
  have hinvD41 : LpDeltaInv accD41 := hinvInv.append (fd41 :: md41)
  have hlenD41 : accD41.length = b + 1 + 12 + 2 + 9 := by simp [accD41, hld41, hlenInv]; omega
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block i2 i3 i1 i5 i6 i4 49 accD41 hinvD41.toLpPreludeInv
    hinvD41.hS (by have := hinvD41.hlen51; omega) hpermS2
  rw [hlenD41] at hfd42
  set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 *
    x i5) (x i6 * x i6) (x i4 * x i4)
  set accD42 := (fd42 :: md42) ++ accD41
  have hinvD42 : LpDeltaInv accD42 := hinvD41.append (fd42 :: md42)
  have hlenD42 : accD42.length = b + 1 + 12 + 2 + 18 := by simp [accD42, hld42, hlenD41]; omega
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block i3 i1 i2 i6 i4 i5 49 accD42 hinvD42.toLpPreludeInv
    hinvD42.hS (by have := hinvD42.hlen51; omega) hpermS3
  rw [hlenD42] at hfd43
  set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 *
    x i6) (x i4 * x i4) (x i5 * x i5)
  set accD43 := (fd43 :: md43) ++ accD42
  have hinvD43 : LpDeltaInv accD43 := hinvD42.append (fd43 :: md43)
  have hlenD43 : accD43.length = b + 1 + 12 + 2 + 27 := by simp [accD43, hld43, hlenD42]; omega
  -- Lookups in accD43
  have hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by
      simp [accD43, accD42, accD41, List.append_assoc]
    rw [hm, idxGetG_append _ accInv _ (by rw [hlenInv]; omega)]
    rw [show b + 1 + 12 = accU2.length + [].length from by rw [hlenU2]; rfl]
    exact get_in_m_lp [finv2] [] accU2 finv1
  have hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by
      simp [accD43, accD42, accD41, List.append_assoc]
    rw [hm, idxGetG_append _ accInv _ (by rw [hlenInv]; omega)]
    rw [show b + 1 + 12 + 1 = accU2.length + [finv1].length from by rw [hlenU2]; rfl]
    exact get_head_lp finv2 [finv1] accU2
  have hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accD41 := by
      simp [accD43, accD42, List.append_assoc]
    rw [hm, idxGetG_append _ accD41 _ (by rw [hlenD41]; omega),
        show b + 1 + 12 + 2 + 8 = accInv.length + md41.length from by rw [hlenInv, hld41]]
    exact get_head_lp fd41 md41 accInv
  have hget_d42 : idxGetG accD43 (b + 1 + 12 + 2 + 17) = some fd42 := by
    rw [show accD43 = (fd43 :: md43) ++ accD42 from rfl,
        idxGetG_append _ accD42 _ (by rw [hlenD42]; omega),
        show b + 1 + 12 + 2 + 17 = accD41.length + md42.length from by rw [hlenD41, hld42]]
    exact get_head_lp fd42 md42 accD41
  have hget_d43 : idxGetG accD43 (b + 1 + 12 + 2 + 26) = some fd43 := by
    rw [show b + 1 + 12 + 2 + 26 = accD42.length + md43.length from by rw [hlenD42, hld43]]
    exact get_head_lp fd43 md43 accD42
  have hAtan43 : idxGetG accD43 b = some fAtan := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41) ++
        [finv2, finv1] ++ (fu2 :: mu2) ++ (fu1 :: mu1)) ++ acc1 := by
      simp [accD43, accD42, accD41, accInv, accU2, accU1, List.append_assoc]
    rw [hm, idxGetG_append _ acc1 b (by omega), hAtan1]
  refine ⟨accD43, ?_, hinvD43, hlenD43, hAtan43, hget_inv1, hget_inv2, hget_d41, hget_d42, hget_d43⟩
  exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain hfu1 hfu2) hfinv) hfd41) hfd42) hfd43

private theorem fold_dirtyRhoAndFin (i1 i2 i3 : Fin 6) (aDih : OxI.QR) (b b4 : Nat)
    (hb : b < b4) (accG : List ((Fin 6 → ℝ) → ℝ)) (hlenG : accG.length = b4 + 30)
    (hinvG : LpDeltaInv accG) (g13 g21 g29 fAtan : (Fin 6 → ℝ) → ℝ)
    (hgg13 : idxGetG accG (b4 + 13) = some g13) (hgg21 : idxGetG accG (b4 + 21) = some g21)
    (hgg29 : idxGetG accG (b4 + 29) = some g29) (hAtanG : idxGetG accG b = some fAtan) :
    let b5 := b4 + 30
    let b6 := b5 + 9
    let b7 := b6 + 2
    ∃ (t7 : (Fin 6 → ℝ) → ℝ) (mFin accA : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        (rhoBlock i1.val b5 ++ rhoBlock i2.val (b5 + 3) ++ rhoBlock i3.val (b5 + 6) ++
         [mkc aDih, mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then b5 + 5 else b5 + 8)
           b6] ++
         [mk2 4 (if i1.val == 0 then b6 + 1 else b5 + 2) (b4 + 13),
          mk2 4 (if i2.val == 0 then b6 + 1 else b5 + 5) (b4 + 21),
          mk2 2 b7 (b7+1),
          mk2 4 (if i3.val == 0 then b6 + 1 else b5 + 8) (b4 + 29),
          mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)])
        accG = some (t7 :: mFin ++ accA) ∧
      mFin.length = 7 ∧ accA.length = b7 ∧ LpDeltaInv accA ∧
      (∀ x,
        let e1 := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
        let e2 := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
        let e3 := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
        t7 x = fAtan x + (e1 * g13 x + e2 * g21 x + e3 * g29 x) * (Real.sqrt (deltaXY x))⁻¹) := by
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock i1 accG hinvG.toLpPreludeInv
  rw [hlenG] at hfr1
  set accR1 := ((fun x => rho (x i1)) :: mr1) ++ accG
  have hinvR1 : LpDeltaInv accR1 := hinvG.append ((fun x => rho (x i1)) :: mr1)
  have hlenR1 : accR1.length = b4 + 30 + 3 := by simp [accR1, hlr1, hlenG]; omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock i2 accR1 hinvR1.toLpPreludeInv
  rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x i2)) :: mr2) ++ accR1
  have hinvR2 : LpDeltaInv accR2 := hinvR1.append ((fun x => rho (x i2)) :: mr2)
  have hlenR2 : accR2.length = b4 + 30 + 6 := by simp [accR2, hlr2, hlenR1]; omega
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock i3 accR2 hinvR2.toLpPreludeInv
  rw [hlenR2] at hfr3
  set accR3 := ((fun x => rho (x i3)) :: mr3) ++ accR2
  have hinvR3 : LpDeltaInv accR3 := hinvR2.append ((fun x => rho (x i3)) :: mr3)
  have hlenR3 : accR3.length = b4 + 30 + 9 := by simp [accR3, hlr3, hlenR2]; omega
  -- Lookups for r1, r2, r3, g13, g21, g29, fAtan in accR3
  set b5 := b4 + 30; set b6 := b5 + 9; set b7 := b6 + 2
  have hget_r1 : idxGetG accR3 (b5 + 2) = some (fun x => rho (x i1)) := by
    have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2)) ++ accR1
      := by
      simp [accR3, accR2, List.append_assoc]
    rw [hm, idxGetG_append _ accR1 _ (by rw [hlenR1]; omega),
        show b5 + 2 = accG.length + mr1.length from by rw [hlenG, hlr1]]
    exact get_head_lp _ mr1 accG
  have hget_r2 : idxGetG accR3 (b5 + 5) = some (fun x => rho (x i2)) := by
    rw [show accR3 = ((fun x => rho (x i3)) :: mr3) ++ accR2 from rfl,
        idxGetG_append _ accR2 _ (by rw [hlenR2]; omega),
        show b5 + 5 = accR1.length + mr2.length from by rw [hlenR1, hlr2]]
    exact get_head_lp _ mr2 accR1
  have hget_r3 : idxGetG accR3 (b5 + 8) = some (fun x => rho (x i3)) := by
    rw [show b5 + 8 = accR2.length + mr3.length from by rw [hlenR2, hlr3]]
    exact get_head_lp _ mr3 accR2
  have hR3_to_G : ∀ idx < b5, idxGetG accR3 idx = idxGetG accG idx := fun idx hi => by
    have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
        ((fun x => rho (x i1)) :: mr1)) ++ accG := by simp [accR3, accR2, accR1,
          List.append_assoc]
    rw [hm, idxGetG_append _ accG idx (by rw [hlenG]; exact hi)]
  have hget_g13 : idxGetG accR3 (b4 + 13) = some g13 := by
    rw [hR3_to_G _ (by omega)]; exact hgg13
  have hget_g21 : idxGetG accR3 (b4 + 21) = some g21 := by
    rw [hR3_to_G _ (by omega)]; exact hgg21
  have hget_g29 : idxGetG accR3 (b4 + 29) = some g29 := by
    rw [hR3_to_G _ (by omega)]; exact hgg29
  have hget_atan : idxGetG accR3 b = some fAtan := by
    rw [hR3_to_G _ (by omega), hAtanG]
  -- Fold `ba` + `bFin` + `tail`
  set faC : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set fRho0 : (Fin 6 → ℝ) → ℝ := fun x =>
    (if i1.val == 0 then rho (x i1) else if i2.val == 0 then rho (x i2) else rho (x i3)) + faC x
  have hba0 : evalLpFunI accR3 (mkc aDih) = some faC := rfl
  have hba1 : evalLpFunI (faC :: accR3)
      (mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then b5 + 5 else b5 + 8) b6) = some
        fRho0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    have htopC : idxGetG (faC :: accR3) b6 = some faC := by
      rw [← hlenR3]
      exact idxGetG_cons_top faC accR3
    rw [htopC]
    by_cases h1 : (i1.val == 0) = true
    · simp only [h1, ↓reduceIte]; rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r1]
      exact some_eq_some_of_fun_lp fun x => by simp [fRho0, h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (i2.val == 0) = true
      · simp only [h2, ↓reduceIte]; rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r2]
        exact some_eq_some_of_fun_lp fun x => by simp [fRho0, h1, h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r3]
        exact some_eq_some_of_fun_lp fun x => by simp [fRho0, h1, h2]
  set accA := fRho0 :: faC :: accR3
  have hinvA : LpDeltaInv accA := hinvR3.append [fRho0, faC]
  have hlenA : accA.length = b7 := by simp [accA, hlenR3, b7, b6, b5]
  set fe1 : (Fin 6 → ℝ) → ℝ := fun x => if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho
    (x i1)
  set fe2 : (Fin 6 → ℝ) → ℝ := fun x => if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho
    (x i2)
  set fe3 : (Fin 6 → ℝ) → ℝ := fun x => if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho
    (x i3)
  have hge1 : idxGetG accA (if i1.val == 0 then b6 + 1 else b5 + 2) = some fe1 := by
    by_cases h1 : (i1.val == 0) = true
    · simp only [h1, ↓reduceIte]
      have : idxGetG accA (b6 + 1) = some fRho0 := by
        rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
        exact get_head_lp fRho0 [faC] accR3
      rw [this]; exact some_eq_some_of_fun_lp fun x => by simp [fRho0, fe1, faC, h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _
        (by rw [hlenR3]; omega), hget_r1]
      exact some_eq_some_of_fun_lp fun x => by simp [fe1, h1]
  have hge2 : idxGetG accA (if i2.val == 0 then b6 + 1 else b5 + 5) = some fe2 := by
    by_cases h2 : (i2.val == 0) = true
    · simp only [h2, ↓reduceIte]
      have h1f : (i1.val == 0) = false ∨ i1 = i2 := by
        by_cases h1 : (i1.val == 0) = true
        · right; exact Fin.ext ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm)
        · left; exact Bool.eq_false_iff.mpr h1
      have : idxGetG accA (b6 + 1) = some fRho0 := by
        rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
        exact get_head_lp fRho0 [faC] accR3
      rw [this]; exact some_eq_some_of_fun_lp fun x => by
        rcases h1f with h1f | rfl
        · simp [fRho0, fe2, faC, h2, h1f]
        · simp [fRho0, fe2, faC, h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _
        (by rw [hlenR3]; omega), hget_r2]
      exact some_eq_some_of_fun_lp fun x => by simp [fe2, h2]
  have hge3 : idxGetG accA (if i3.val == 0 then b6 + 1 else b5 + 8) = some fe3 := by
    by_cases h3 : (i3.val == 0) = true
    · simp only [h3, ↓reduceIte]
      have : idxGetG accA (b6 + 1) = some fRho0 := by
        rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
        exact get_head_lp fRho0 [faC] accR3
      rw [this]; exact some_eq_some_of_fun_lp fun x => by
        by_cases h1 : (i1.val == 0) = true
        · have : i1 = i3 := Fin.ext ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h3).symm)
          subst this; simp [fRho0, fe3, faC, h1]
        · by_cases h2 : (i2.val == 0) = true
          · have : i2 = i3 := Fin.ext ((beq_iff_eq.mp h2).trans (beq_iff_eq.mp h3).symm)
            subst this; simp [fRho0, fe3, faC, h1, h2]
          · simp [fRho0, fe3, faC, h1, h2, h3]
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _
        (by rw [hlenR3]; omega), hget_r3]
      exact some_eq_some_of_fun_lp fun x => by simp [fe3, h3]
  have ha_r3 : ∀ (idx : Nat), idx < b6 → idxGetG accA idx = idxGetG accR3 idx := fun idx hi => by
    rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _ (by rw [hlenR3]; exact
      hi)]
  obtain ⟨t7, mFin, hfFin, hlenFin, ht7_fin⟩ :=
    fold_dirtyFinBlock b b4 b7
      (if i1.val == 0 then b6 + 1 else b5 + 2)
      (if i2.val == 0 then b6 + 1 else b5 + 5)
      (if i3.val == 0 then b6 + 1 else b5 + 8)
      accA hinvA hlenA (by omega) fe1 fe2 fe3 g13 g21 g29 fAtan
      (by split <;> omega) (by split <;> omega)
      (by omega) (by omega)
      hge1 hge2 hge3
      (by rw [ha_r3 _ (by omega)]; exact hget_g13)
      (by rw [ha_r3 _ (by omega)]; exact hget_g21)
      (by rw [ha_r3 _ (by omega)]; exact hget_g29)
      (by rw [ha_r3 _ (by omega)]; exact hget_atan)
  have hfBa : FoldI evalLpFunI
      [mkc aDih, mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then b5 + 5 else b5 + 8) b6]
        accR3 = some accA := fold_cons_eq hba0 (fold_cons_eq hba1 rfl)
  refine ⟨t7, mFin, accA, ?_, hlenFin, hlenA, hinvA, fun x => ?_⟩
  · exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      hfr1 hfr2) hfr3) hfBa) hfFin
  · exact ht7_fin x

private theorem fold_dirtyNegation {b : Nat} {acc tail : List ((Fin 6 → ℝ) → ℝ)}
    (hlen : acc.length = b) (htail : tail.length = 7) (hinv : LpDeltaInv acc)
    (hbase : 12 < b) (f : (Fin 6 → ℝ) → ℝ) :
    FoldI evalLpFunI [mk2 3 12 (b + 7)] (f :: tail ++ acc) =
      some ((fun x => 0 - f x) :: (f :: tail ++ acc)) := by
  apply fold_cons_eq _ rfl
  simp only [evalLpFunI, evalLpFun, mk2]
  have hzero : idxGetG ((f :: tail) ++ acc) 12 = some (fun _ => 0) := by
    rw [idxGetG_append _ acc 12 (hlen ▸ hbase), hinv.hc0]
  have htop : idxGetG ((f :: tail) ++ acc) (b + 7) = some f := by
    rw [show b + 7 = acc.length + tail.length by rw [hlen, htail]]
    exact get_head_lp f tail acc
  rw [hzero, htop]

theorem fold_mkDirtyDerivNodes {root : CBox6} (hcond : LpDeltaCond root)
    (kDirty : Fin 3) (negate : Bool) (aDih : OxI.QR) (tag : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDirtyDerivNodes kDirty negate aDih tag s0 s1 s2 s3) [] = some (ff
      :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x) := by
  -- Evaluate `mkDirtyDerivNodes` compositionally via `fold_lpPreludeDelta`, `fold_lpDihBlock`,
  -- `fold_upsBlock`, `fold_d4Block`, `fold_rhoBlock`
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  have hklt : kDirty.val < 3 := kDirty.isLt
  obtain ⟨fdih, mdih, hfoldDih, hlenDih, hfdih⟩ := fold_lpDihBlock hcond kDirty.val hklt tag acc0
    hinv0
  rw [hlen0] at hfoldDih hlenDih
  set accDih := (fdih :: mdih) ++ acc0
  have hinvDih : LpDeltaInv accDih := hinv0.append (fdih :: mdih)
  have hlenDihTot : accDih.length = 51 + (lpDihBlock kDirty.val tag 51).length := by
    simp only [accDih, List.length_append, hlenDih, hlen0]; omega
  set b := 51 + (lpDihBlock kDirty.val tag 51).length
  have hdih_get : idxGetG accDih (51 + (lpDihBlock kDirty.val tag 51).length - 1) = some fdih := by
    have heq : 51 + (lpDihBlock kDirty.val tag 51).length - 1 = (mdih ++ acc0).length := by
      simp only [List.length_append, hlen0]; simp only [List.length_cons] at hlenDih; omega
    rw [heq]; exact idxGetG_cons_top fdih (mdih ++ acc0)
  set fAtan : (Fin 6 → ℝ) → ℝ := fun x => fdih x * ((25 / 13 : ℝ) * const1)
  have hfoldAtan : FoldI evalLpFunI [mk2 4 (51 + (lpDihBlock kDirty.val tag 51).length - 1) 22]
    accDih = some (fAtan :: accDih) := by
    refine fold_cons_eq ?_ rfl
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hdih_get, hinvDih.hRhoSlope]
  -- Proceed by `fin_cases kDirty` so all 6 indices `(i1..i6)` are concrete `Fin 6` literals
  have hstep_k : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6) (acc1 : List ((Fin 6 → ℝ) → ℝ))
      (hinv1 : LpDeltaInv acc1) (hb1 : acc1.length = b + 1) (hAtan1 : idxGetG acc1 b = some fAtan)
      (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
        + x i6 * x i6 = sumX x),
      let b4 := b + 1 + 12 + 2 + 27
      let invU126 := b + 1 + 12
      let invU135 := b + 1 + 12 + 1
      let d41 := b + 1 + 12 + 2 + 8
      let d42 := b + 1 + 12 + 2 + 17
      let d43 := b + 1 + 12 + 2 + 26
      let b5 := b4 + 30
      let b6 := b5 + 9
      let b7 := b6 + 2
      let r1 := b5 + 2
      let r2 := b5 + 5
      let r3 := b5 + 8
      let e1 := if i1.val == 0 then b6 + 1 else r1
      let e2 := if i2.val == 0 then b6 + 1 else r2
      let e3 := if i3.val == 0 then b6 + 1 else r3
      ∃ ff fs, FoldI evalLpFunI (upsBlock (6 + i1.val) (6 + i2.val) (6 + i6.val) (b + 1) ++
           upsBlock (6 + i1.val) (6 + i3.val) (6 + i5.val) (b + 1 + 6) ++
           [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] ++
           d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val) 49
             (b + 1 + 12 + 2) ++
           d4Block (6 + i2.val) (6 + i3.val) (6 + i1.val) (6 + i5.val) (6 + i6.val) (6 + i4.val) 49
             (b + 1 + 12 + 2 + 9) ++
           d4Block (6 + i3.val) (6 + i1.val) (6 + i2.val) (6 + i6.val) (6 + i4.val) (6 + i5.val) 49
             (b + 1 + 12 + 2 + 18) ++
           [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
            mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
            mk2 4 (b4+6) invU126, mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
            mk2 4 (b4+9) invU135, mk2 2 (b4+7) (b4+10), mk2 4 d41 (b4+11), mk2 2 (b4+4) (b4+12),
            mk2 5 i2.val 0, mk2 4 i1.val (b4+14), mk2 3 (6 + i2.val) (6 + i3.val),
            mk2 2 (b4+16) (6 + i4.val), mk2 3 12 (b4+17), mk2 4 d42 (b4+7), mk2 2 (b4+18) (b4+19),
            mk2 4 (b4+15) (b4+20), mk2 5 i3.val 0, mk2 4 i1.val (b4+22),
            mk2 3 (6 + i3.val) (6 + i2.val), mk2 2 (b4+24) (6 + i4.val), mk2 3 12 (b4+25),
            mk2 4 d43 (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] ++
           rhoBlock i1.val b5 ++ rhoBlock i2.val (b5 + 3) ++ rhoBlock i3.val (b5 + 6) ++
           [mkc aDih, mk2 2 (if i1.val == 0 then r1 else if i2.val == 0 then r2 else r3) b6] ++
           [mk2 4 e1 (b4 + 13), mk2 4 e2 (b4 + 21),
            mk2 2 b7 (b7+1), mk2 4 e3 (b4 + 29), mk2 2 (b7+2) (b7+3),
            mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] ++
           (if negate then [mk2 3 12 (b7+7)] else [])) acc1 = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x →
          let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
          let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
          let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
          let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
          let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
          let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
          let d41 := deltaX4 x1 x2 x3 x4 x5 x6
          let d42 := deltaX4 x2 x3 x1 x5 x6 x4
          let d43 := deltaX4 x3 x1 x2 x6 x4 x5
          let g1 := -(-2*x1 + x2 + x3 - 2*x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5
            - x1) * u135⁻¹)
          let g2 := (x i1 * (x i2)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
          let g3 := (x i1 * (x i3)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
          let raw := fdih x * ((25 / 13 : ℝ) * const1) + (e1v * g1 + e2v * g2 + e3v * g3) *
            (Real.sqrt (deltaXY x))⁻¹
          ff x = if negate then -raw else raw) := by
    intro i1 i2 i3 i4 i5 i6 acc1 hinv1 hb1 hAtan1 hpermS
    obtain ⟨accD43, hGeo, hinvD43, hlenD43, hAtan43, hget_inv1, hget_inv2,
      hget_d41, hget_d42, hget_d43⟩ :=
      fold_dirtyGeometry i1 i2 i3 i4 i5 i6 b acc1 hinv1 hb1 fAtan hAtan1 hpermS
    set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
    set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5)
    set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹
    set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2 x)⁻¹
    set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 *
      x i4) (x i5 * x i5) (x i6 * x i6)
    set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 *
      x i5) (x i6 * x i6) (x i4 * x i4)
    set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 *
      x i6) (x i4 * x i4) (x i5 * x i5)
    -- Fold the 30-node bG block
    set b4 := b + 1 + 12 + 2 + 27
    have hb4_eq : accD43.length = b4 := hlenD43
    obtain ⟨g13, g21, g29, mG, hfG, hlenG_m, hgg13, hgg21, hgg29, hg_eq⟩ :=
      fold_dirtyGBlock i1 i2 i3 i4 i5 i6 b accD43 hinvD43 hb4_eq finv1 finv2 fd41 fd42 fd43
        hget_inv1 hget_inv2 hget_d41 hget_d42 hget_d43
    -- Now fold rho1, rho2, rho3
    set accG := mG ++ accD43
    have hinvG : LpDeltaInv accG := hinvD43.append mG
    have hlenG : accG.length = b4 + 30 := by simp [accG, hlenG_m, hb4_eq]; omega
    set b5 := b4 + 30
    set b6 := b5 + 9
    set b7 := b6 + 2
    have hb4 : b < b4 := by omega
    have hAtanG : idxGetG accG b = some fAtan := by
      rw [idxGetG_append mG accD43 b (by omega), hAtan43]
    obtain ⟨t7, mFin, accA, hfTail, hlenFin, hlenA, hinvA, ht7_fin⟩ :=
      fold_dirtyRhoAndFin i1 i2 i3 aDih b b4 hb4 accG hlenG hinvG g13 g21 g29 fAtan
        hgg13 hgg21 hgg29 hAtanG
    have ht7_eq : ∀ x, t7 x =
        let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
        let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
        let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
        let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
        let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
        let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
        let d41 := deltaX4 x1 x2 x3 x4 x5 x6
        let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let d43 := deltaX4 x3 x1 x2 x6 x4 x5
        let g1 := -(-2*x1 + x2 + x3 - 2*x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 -
          x1) * u135⁻¹)
        let g2 := (x i1 * (x i2)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
        let g3 := (x i1 * (x i3)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
        fdih x * ((25 / 13 : ℝ) * const1) + (e1v * g1 + e2v * g2 + e3v * g3) * (Real.sqrt (deltaXY
          x))⁻¹ := by
      intro x
      obtain ⟨h13, h21, h29⟩ := hg_eq x
      rw [ht7_fin x, h13, h21, h29]
      simp only [fAtan, finv1, finv2, fu1, fu2, fd41, fd42, fd43]
      rw [← hpermS x]; ring
    have hchain_main := fold_append_chain (fold_append_chain hGeo hfG) hfTail
    cases negate
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨t7, mFin ++ accA, ?_, fun x _ => ht7_eq x⟩
      simpa only [List.append_assoc, List.cons_append] using hchain_main
    · simp only [↓reduceIte]
      set t8 : (Fin 6 → ℝ) → ℝ := fun x => 0 - t7 x
      have hq8 := fold_dirtyNegation hlenA hlenFin hinvA (by omega) t7
      refine ⟨t8, t7 :: mFin ++ accA, ?_, fun x _ => by simp only [t8, zero_sub, ht7_eq x]⟩
      simpa only [List.append_assoc] using fold_append_chain hchain_main hq8
  have hpre : FoldI evalLpFunI (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++
      lpDihBlock kDirty.val tag 51 ++ [mk2 4 (51 + (lpDihBlock kDirty.val tag 51).length - 1) 22])
        [] =
      some (fAtan :: accDih) := by
    have hraw := fold_append_chain (fold_append_chain hfold0 hfoldDih) hfoldAtan
    simp only [List.append_assoc] at hraw ⊢
    exact hraw
  have hinv1 : LpDeltaInv (fAtan :: accDih) := hinvDih.append [fAtan]
  have hb1 : (fAtan :: accDih).length = b + 1 := by simp [hlenDihTot, b]
  have hAtan1 : idxGetG (fAtan :: accDih) b = some fAtan := by
    rw [show b = accDih.length from hlenDihTot.symm]; exact idxGetG_cons_top fAtan accDih
  fin_cases kDirty
  · obtain ⟨ff, fs, htail, hff⟩ := hstep_k 0 1 2 3 4 5 (fAtan :: accDih) hinv1 hb1 hAtan1
      (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x hx => ?_⟩
    · have hall := fold_append_chain hpre htail
      unfold mkDirtyDerivNodes cycPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x hx]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx,
      cycDihY]
      have hdeq : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
      rw [hdeq]; rfl
  · obtain ⟨ff, fs, htail, hff⟩ := hstep_k 1 2 0 4 5 3 (fAtan :: accDih) hinv1 hb1 hAtan1
      (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x hx => ?_⟩
    · have hall := fold_append_chain hpre htail
      unfold mkDirtyDerivNodes cycPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x hx]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx,
      cycDihY]
      have hdeq : deltaXY x = deltaY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
        unfold deltaXY deltaY deltaX
        ring
      rw [hdeq]; rfl
  · obtain ⟨ff, fs, htail, hff⟩ := hstep_k 2 0 1 5 3 4 (fAtan :: accDih) hinv1 hb1 hAtan1
      (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x hx => ?_⟩
    · have hall := fold_append_chain hpre htail
      unfold mkDirtyDerivNodes cycPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x hx]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx,
      cycDihY]
      have hdeq : deltaXY x = deltaY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
        unfold deltaXY deltaY deltaX
        ring
      rw [hdeq]; rfl

end Kepler.Nli.Engines.LpCompact
