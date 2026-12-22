/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks

/-!
# LpCompact L2+ Unimodality & Concavity DAG Bridges

Modular sub-module of `BridgesL2Plus`: `mkMOnlyNodes`, `mkMuNodes`, `mkUy2Nodes`,
`mkCleanDerivLinNodes`, and `mkPureConcNodes`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY euler_deltaX_eq)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Filter
open scoped Topology BigOperators


private theorem fold_cons_start {α : Type} {d : Nat} {step : List α → OxI.NNode d → Option α}
    {n : OxI.NNode d} {ns : List (OxI.NNode d)} {acc res : List α} {v : α}
    (h1 : step acc n = some v)
    (h2 : FoldI step ns ([v] ++ acc) = some res) :
    FoldI step (n :: ns) acc = some res :=
  fold_cons_eq h1 h2

private theorem fold_cons_app {α : Type} {d : Nat} {step : List α → OxI.NNode d → Option α}
    {n : OxI.NNode d} {ns : List (OxI.NNode d)} {m acc res : List α} {v : α}
    (h1 : step (m ++ acc) n = some v)
    (h2 : FoldI step ns ((v :: m) ++ acc) = some res) :
    FoldI step (n :: ns) (m ++ acc) = some res :=
  fold_cons_eq h1 h2

/-! ### L2+ DAG 3: `mkMOnlyNodes` (`-M'(x4) > 0`, pure polynomial) -/

/-- Negative weighted dihedral polynomial with the specified cyclic edge ordering. -/
noncomputable def mOnlyTarget (slot : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => -mpPolyCore (rho (x 0)) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => -mpPolyCore (rho (x 1)) (rho (x 2)) (rho (x 0)) (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => -mpPolyCore (rho (x 2)) (rho (x 0)) (rho (x 1)) (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

private theorem fold_m_only_tail
    (i1 i2 i3 : Fin 6) (accR3 : List ((Fin 6 → ℝ) → ℝ))
    (hlR3 : accR3.length = 63) (hinvR3 : LpPreludeInv accR3)
    (n25 n27 n29 fd42 fd43 fUp : (Fin 6 → ℝ) → ℝ)
    (hg25 : idxGetG accR3 25 = some n25) (hg27 : idxGetG accR3 27 = some n27)
    (hg29 : idxGetG accR3 29 = some n29) (hg43 : idxGetG accR3 43 = some fd42)
    (hg52 : idxGetG accR3 52 = some fd43) (hg53 : idxGetG accR3 53 = some fUp)
    (hg56 : idxGetG accR3 56 = some (fun x => rho (x i1)))
    (hg59 : idxGetG accR3 59 = some (fun x => rho (x i2)))
    (hg62 : idxGetG accR3 62 = some (fun x => rho (x i3)))
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : (Fin 6 → ℝ) → ℝ)
    (h_t0 : t0 = fun x => x i2 * x i3)
    (h_t1 : t1 = fun x => x i1 * t0 x)
    (h_t2 : t2 = fun x => rho (x i1) * t1 x)
    (h_t3 : t3 = fun x => 2 * t2 x)
    (h_t4 : t4 = fun x => t3 x * fUp x)
    (h_t5 : t5 = fun x => rho (x i2) * x i3)
    (h_t6 : t6 = fun x => n29 x * n25 x)
    (h_t7 : t7 = fun x => t6 x + fd42 x)
    (h_t8 : t8 = fun x => t5 x * t7 x)
    (h_t9 : t9 = fun x => t4 x - t8 x)
    (h_t10 : t10 = fun x => rho (x i3) * x i2)
    (h_t11 : t11 = fun x => n27 x * n25 x)
    (h_t12 : t12 = fun x => t11 x + fd43 x)
    (h_t13 : t13 = fun x => t10 x * t12 x)
    (h_t14 : t14 = fun x => t9 x - t13 x)
    (h_t15 : t15 = fun x => 0 - t14 x) :
    FoldI evalLpFunI
        [mk2 4 i2.val i3.val, mk2 4 i1.val 63, mk2 4 56 64, mk2 4 14 65, mk2 4 66 53,
         mk2 4 59 i3.val, mk2 4 29 25, mk2 2 69 43, mk2 4 68 70, mk2 3 67 71,
         mk2 4 62 i2.val, mk2 4 27 25, mk2 2 74 52, mk2 4 73 75, mk2 3 72 76, mk2 3 12 77] accR3 =
        some (t15 :: [t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++
          accR3) := by
  have go : ∀ m idx, idx < 63 → idxGetG (m ++ accR3) idx = idxGetG accR3 idx := fun m idx hi =>
    idxGetG_append m accR3 idx (by omega)
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ rfl)))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [hinvR3.hy i2, hinvR3.hy i3, h_t0]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ i1.val (by omega), hinvR3.hy i1, show
    (63:Nat) = 63 + [].length from rfl, lp_hd accR3 hlR3 t0 [], h_t1]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 56 (by omega), hg56, show (64:Nat) = 63 +
    [t0].length from rfl, lp_hd accR3 hlR3 t1 _, h_t2]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 14 (by omega), hinvR3.hc2, show (65:Nat) =
    63 + [t1, t0].length from rfl, lp_hd accR3 hlR3 t2 _, h_t3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (66:Nat) = 63 + [t2, t1, t0].length from
    rfl, lp_hd accR3 hlR3 t3 _, go _ 53 (by omega), hg53, h_t4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 59 (by omega), hg59, go _ i3.val (by
    omega), hinvR3.hy i3, h_t5]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 29 (by omega), hg29, go _ 25 (by omega),
    hg25, h_t6]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (69:Nat) = 63 + [t5, t4, t3, t2, t1,
    t0].length from rfl, lp_hd accR3 hlR3 t6 _, go _ 43 (by omega), hg43, h_t7]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (68:Nat) = 63 + [t4, t3, t2, t1, t0].length
    from rfl, lp_st accR3 hlR3 t5 [t7, t6] _, show (70:Nat) = 63 + [t6, t5, t4, t3, t2, t1,
    t0].length from rfl, lp_hd accR3 hlR3 t7 _, h_t8]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (67:Nat) = 63 + [t3, t2, t1, t0].length
    from rfl, lp_st accR3 hlR3 t4 [t8, t7, t6, t5] _, show (71:Nat) = 63 + [t7, t6, t5, t4, t3,
    t2, t1, t0].length from rfl, lp_hd accR3 hlR3 t8 _, h_t9]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 62 (by omega), hg62, go _ i2.val (by
    omega), hinvR3.hy i2, h_t10]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 27 (by omega), hg27, go _ 25 (by omega),
    hg25, h_t11]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (74:Nat) = 63 + [t10, t9, t8, t7, t6, t5,
    t4, t3, t2, t1, t0].length from rfl, lp_hd accR3 hlR3 t11 _, go _ 52 (by omega), hg52,
    h_t12]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (73:Nat) = 63 + [t9, t8, t7, t6, t5, t4,
    t3, t2, t1, t0].length from rfl, lp_st accR3 hlR3 t10 [t12, t11] _, show (75:Nat) = 63 +
    [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0].length from rfl, lp_hd accR3 hlR3 t12 _,
    h_t13]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (72:Nat) = 63 + [t8, t7, t6, t5, t4, t3,
    t2, t1, t0].length from rfl, lp_st accR3 hlR3 t9 [t13, t12, t11, t10] _, show (76:Nat) = 63
    + [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0].length from rfl, lp_hd accR3 hlR3
    t13 _, h_t14]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 12 (by omega), hinvR3.hc0, show (77:Nat) =
    63 + [t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0].length from rfl, lp_hd
    accR3 hlR3 t14 _, h_t15]

private theorem fold_m_only_initial (i1 i2 i3 i4 i5 i6 : Fin 6)
    (hpermS : ∀ x : Fin 6 → ℝ,
      x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 + x i6 * x i6 = sumX x)
    (acc0 : List ((Fin 6 → ℝ) → ℝ)) (hl0 : acc0.length = 24) (hinv0 : LpPreludeInv acc0) :
    let X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
    let X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
    let X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
    let X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
    let X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
    let X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
    let n24 : (Fin 6 → ℝ) → ℝ := fun x => X2 x + X3 x
    let n25 : (Fin 6 → ℝ) → ℝ := fun x => n24 x - X4 x
    let n26 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X3 x
    let n27 : (Fin 6 → ℝ) → ℝ := fun x => n26 x - X5 x
    let n28 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X2 x
    let n29 : (Fin 6 → ℝ) → ℝ := fun x => n28 x - X6 x
    let n30 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X2 x
    let n31 : (Fin 6 → ℝ) → ℝ := fun x => n30 x + X3 x
    let n32 : (Fin 6 → ℝ) → ℝ := fun x => X4 x + X5 x
    let n33 : (Fin 6 → ℝ) → ℝ := fun x => n32 x + X6 x
    let mH := [sumX, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24]
    FoldI evalLpFunI [mk2 2 (6+i2.val) (6+i3.val), mk2 3 24 (6+i4.val), mk2 2 (6+i1.val)
      (6+i3.val),
        mk2 3 26 (6+i5.val), mk2 2 (6+i1.val) (6+i2.val), mk2 3 28 (6+i6.val), mk2 2 (6+i1.val)
          (6+i2.val),
        mk2 2 30 (6+i3.val), mk2 2 (6+i4.val) (6+i5.val), mk2 2 32 (6+i6.val), mk2 2 31 33] acc0 =
          some (mH ++ acc0) := by
  intro X1 X2 X3 X4 X5 X6 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 mH
  have hn34 : (fun x => n31 x + n33 x) = sumX := by
    funext x
    rw [← hpermS x]
    simp only [n33, n32, n31, n30, X1, X2, X3, X4, X5, X6]
    ring
  have gx : ∀ m (j : Fin 6), idxGetG (m ++ acc0) (6 + j.val) = some (fun x => x j * x j) := fun
    m j => by rw [idxGetG_append m acc0 (6 + j.val) (by omega)]; exact hinv0.hx j
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
      (fold_cons_app ?_ rfl))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv0.hx i2, hinv0.hx i3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24:Nat) = 24 + [].length from rfl, lp_hd
    acc0 hl0 n24 [], gx _ i4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ i1, gx _ i3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (26:Nat) = 24 + [n25, n24].length from rfl,
    lp_hd acc0 hl0 n26 _, gx _ i5]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ i1, gx _ i2]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (28:Nat) = 24 + [n27, n26, n25, n24].length
    from rfl, lp_hd acc0 hl0 n28 _, gx _ i6]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ i1, gx _ i2]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (30:Nat) = 24 + [n29, n28, n27, n26, n25,
    n24].length from rfl, lp_hd acc0 hl0 n30 _, gx _ i3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ i4, gx _ i5]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (32:Nat) = 24 + [n31, n30, n29, n28, n27,
    n26, n25, n24].length from rfl, lp_hd acc0 hl0 n32 _, gx _ i6]
  · rw [← hn34]; simp only [evalLpFunI, evalLpFun, mk2]
    rw [show (31:Nat) = 24 + [n30, n29, n28, n27, n26, n25, n24].length from rfl, lp_st acc0 hl0
      n31 [n33, n32] _,
        show (33:Nat) = 24 + [n32, n31, n30, n29, n28, n27, n26, n25, n24].length from rfl,
          lp_hd acc0 hl0 n33 _]

theorem fold_mkMOnlyNodes (slot : Fin 3) :
    ∃ ff fs, FoldI evalLpFunI (mkMOnlyNodes slot) [] = some (ff :: fs) ∧
      (∀ x, ff x = mOnlyTarget slot x) := by
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6)
      (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
          + x i6 * x i6 = sumX x),
      let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
      let x4 := 6 + i4.val; let x5 := 6 + i5.val; let x6 := 6 + i6.val
      let bHead : List (OxI.NNode 6) := [
        mk2 2 x2 x3, mk2 3 24 x4, mk2 2 x1 x3, mk2 3 26 x5, mk2 2 x1 x2, mk2 3 28 x6,
        mk2 2 x1 x2, mk2 2 30 x3, mk2 2 x4 x5, mk2 2 32 x6, mk2 2 31 33]
      let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35
      let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44
      let bUp : List (OxI.NNode 6) := [mk2 4 14 25]
      let br1 := rhoBlock i1.val 54; let br2 := rhoBlock i2.val 57; let br3 := rhoBlock i3.val 60
      let bTail : List (OxI.NNode 6) := [
        mk2 4 i2.val i3.val, mk2 4 i1.val 63, mk2 4 56 64, mk2 4 14 65, mk2 4 66 53,
        mk2 4 59 i3.val, mk2 4 29 25, mk2 2 69 43, mk2 4 68 70, mk2 3 67 71,
        mk2 4 62 i2.val, mk2 4 27 25, mk2 2 74 52, mk2 4 73 75, mk2 3 72 76, mk2 3 12 77]
      ∃ ff fs, FoldI evalLpFunI (lpPreludeNodes ++ bHead ++ bd42 ++ bd43 ++ bUp ++ br1 ++ br2 ++ br3
        ++ bTail) [] =
        some (ff :: fs) ∧
        (∀ x, ff x = -mpPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1) (x i2) (x i3) (x i4)
          (x i5) (x i6)) := by
    intro i1 i2 i3 i4 i5 i6 hpermS
    obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
    set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
    set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
    set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
    set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
    set X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
    set X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
    set n24 : (Fin 6 → ℝ) → ℝ := fun x => X2 x + X3 x
    set n25 : (Fin 6 → ℝ) → ℝ := fun x => n24 x - X4 x
    set n26 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X3 x
    set n27 : (Fin 6 → ℝ) → ℝ := fun x => n26 x - X5 x
    set n28 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X2 x
    set n29 : (Fin 6 → ℝ) → ℝ := fun x => n28 x - X6 x
    set n30 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X2 x
    set n31 : (Fin 6 → ℝ) → ℝ := fun x => n30 x + X3 x
    set n32 : (Fin 6 → ℝ) → ℝ := fun x => X4 x + X5 x
    set n33 : (Fin 6 → ℝ) → ℝ := fun x => n32 x + X6 x
    set mH := [sumX, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24]
    have hfH := fold_m_only_initial i1 i2 i3 i4 i5 i6 hpermS acc0 hl0 hinv0
    set accH := mH ++ acc0
    have hinvH : LpPreludeInv accH := hinv0.append mH
    have hlH : accH.length = 35 := by simp [accH, mH, hl0]
    have hg25H : idxGetG accH 25 = some n25 := by
      rw [show (25:Nat) = acc0.length + [n24].length
      from by simp [hl0]]
      exact get_in_m_lp [sumX, n33, n32, n31, n30, n29, n28, n27, n26] [n24]
          acc0 n25
    have hg27H : idxGetG accH 27 = some n27 := by
      rw [show (27:Nat) = acc0.length + [n26, n25,
      n24].length from by simp [hl0]]
      exact get_in_m_lp [sumX, n33, n32, n31, n30, n29, n28] _ acc0
          n27
    have hg29H : idxGetG accH 29 = some n29 := by
      rw [show (29:Nat) = acc0.length + [n28, n27, n26,
      n25, n24].length from by simp [hl0]]
      exact get_in_m_lp [sumX, n33, n32, n31, n30] _ acc0 n29
    have hg34H : idxGetG accH 34 = some sumX := by rw [show (34:Nat) = acc0.length + [n33, n32, n31,
      n30, n29, n28, n27, n26, n25, n24].length from by simp [hl0]]; exact get_head_lp sumX _ acc0
    obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block i2 i3 i1 i5 i6 i4 34 accH hinvH hg34H (by omega)
      (fun x => by rw [← hpermS x]; ring)
    rw [hlH] at hfd42
    set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 *
      x i5) (x i6 * x i6) (x i4 * x i4)
    set acc42 := (fd42 :: md42) ++ accH
    have hinv42 : LpPreludeInv acc42 := hinvH.append _
    have hl42 : acc42.length = 44 := by simp [acc42, hld42, hlH]
    obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block i3 i1 i2 i6 i4 i5 34 acc42 hinv42 (by rw
      [idxGetG_append _ accH 34 (by omega), hg34H]) (by omega) (fun x => by rw [← hpermS x]; ring)
    rw [hl42] at hfd43
    set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 *
      x i6) (x i4 * x i4) (x i5 * x i5)
    set acc43 := (fd43 :: md43) ++ acc42
    have hinv43 : LpPreludeInv acc43 := hinv42.append _
    have hl43 : acc43.length = 53 := by simp [acc43, hld43, hl42]
    have hg25_43 : idxGetG acc43 25 = some n25 := by
      rw [show acc43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accH by simp [acc43, acc42,
        List.append_assoc],
          idxGetG_append _ accH 25 (by omega), hg25H]
    set fUp : (Fin 6 → ℝ) → ℝ := fun x => 2 * n25 x
    have hfUp : FoldI evalLpFunI [mk2 4 14 25] acc43 = some ([fUp] ++ acc43) := by
      refine fold_cons_eq ?_ rfl
      simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv43.hc2, hg25_43]
    set accUp := [fUp] ++ acc43
    have hinvUp : LpPreludeInv accUp := hinv43.append _
    have hlUp : accUp.length = 54 := by simp [accUp, hl43]
    obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock i1 accUp hinvUp; rw [hlUp] at hfr1
    set accR1 := ((fun x => rho (x i1)) :: mr1) ++ accUp
    have hinvR1 : LpPreludeInv accR1 := hinvUp.append _
    have hlR1 : accR1.length = 57 := by simp [accR1, hlr1, hlUp]
    obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock i2 accR1 hinvR1; rw [hlR1] at hfr2
    set accR2 := ((fun x => rho (x i2)) :: mr2) ++ accR1
    have hinvR2 : LpPreludeInv accR2 := hinvR1.append _
    have hlR2 : accR2.length = 60 := by simp [accR2, hlr2, hlR1]
    obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock i3 accR2 hinvR2; rw [hlR2] at hfr3
    set accR3 := ((fun x => rho (x i3)) :: mr3) ++ accR2
    have hinvR3 : LpPreludeInv accR3 := hinvR2.append _
    have hlR3 : accR3.length = 63 := by simp [accR3, hlr3, hlR2]
    have hprefH : ∀ idx, idx < 35 → idxGetG accR3 idx = idxGetG accH idx := fun idx hi => by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
          ((fun x => rho (x i1)) :: mr1) ++ [fUp] ++ (fd43 :: md43) ++ (fd42 :: md42)) ++ accH := by
        simp [accR3, accR2, accR1, accUp, acc43, acc42, List.append_assoc]
      rw [hm, idxGetG_append _ accH idx (by omega)]
    have hg25 : idxGetG accR3 25 = some n25 := by rw [hprefH 25 (by omega), hg25H]
    have hg27 : idxGetG accR3 27 = some n27 := by rw [hprefH 27 (by omega), hg27H]
    have hg29 : idxGetG accR3 29 = some n29 := by rw [hprefH 29 (by omega), hg29H]
    have hg43 : idxGetG accR3 43 = some fd42 := by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
          ((fun x => rho (x i1)) :: mr1) ++ [fUp] ++ (fd43 :: md43)) ++ acc42 := by
        simp [accR3, accR2, accR1, accUp, acc43, List.append_assoc]
      rw [hm, idxGetG_append _ acc42 43 (by omega), show (43:Nat) = accH.length + md42.length from
        by simp [hlH, hld42]]
      exact get_head_lp fd42 md42 accH
    have hg52 : idxGetG accR3 52 = some fd43 := by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
          ((fun x => rho (x i1)) :: mr1) ++ [fUp]) ++ acc43 := by
        simp [accR3, accR2, accR1, accUp, List.append_assoc]
      rw [hm, idxGetG_append _ acc43 52 (by omega), show (52:Nat) = acc42.length + md43.length from
        by simp [hl42, hld43]]
      exact get_head_lp fd43 md43 acc42
    have hg53 : idxGetG accR3 53 = some fUp := by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
          ((fun x => rho (x i1)) :: mr1)) ++ accUp := by simp [accR3, accR2, accR1,
            List.append_assoc]
      rw [hm, idxGetG_append _ accUp 53 (by omega), show (53:Nat) = acc43.length + [].length from by
        simp [hl43]]
      exact get_head_lp fUp [] acc43
    have hg56 : idxGetG accR3 56 = some (fun x => rho (x i1)) := by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2)) ++ accR1
        := by simp [accR3, accR2, List.append_assoc]
      rw [hm, idxGetG_append _ accR1 56 (by omega), show (56:Nat) = accUp.length + mr1.length from
        by simp [hlUp, hlr1]]
      exact get_head_lp _ mr1 accUp
    have hg59 : idxGetG accR3 59 = some (fun x => rho (x i2)) := by
      rw [idxGetG_append _ accR2 59 (by omega), show (59:Nat) = accR1.length + mr2.length from by
        simp [hlR1, hlr2]]
      exact get_head_lp _ mr2 accR1
    have hg62 : idxGetG accR3 62 = some (fun x => rho (x i3)) := by
      rw [show (62:Nat) = accR2.length + mr3.length from by simp [hlR2, hlr3]]; exact get_head_lp _
        mr3 accR2
    let t0 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i3
    have h_t0 : t0 = fun x => x i2 * x i3 := rfl
    let t1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * t0 x
    have h_t1 : t1 = fun x => x i1 * t0 x := rfl
    let t2 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i1) * t1 x
    have h_t2 : t2 = fun x => rho (x i1) * t1 x := rfl
    let t3 : (Fin 6 → ℝ) → ℝ := fun x => 2 * t2 x
    have h_t3 : t3 = fun x => 2 * t2 x := rfl
    let t4 : (Fin 6 → ℝ) → ℝ := fun x => t3 x * fUp x
    have h_t4 : t4 = fun x => t3 x * fUp x := rfl
    let t5 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i2) * x i3
    have h_t5 : t5 = fun x => rho (x i2) * x i3 := rfl
    let t6 : (Fin 6 → ℝ) → ℝ := fun x => n29 x * n25 x
    have h_t6 : t6 = fun x => n29 x * n25 x := rfl
    let t7 : (Fin 6 → ℝ) → ℝ := fun x => t6 x + fd42 x
    have h_t7 : t7 = fun x => t6 x + fd42 x := rfl
    let t8 : (Fin 6 → ℝ) → ℝ := fun x => t5 x * t7 x
    have h_t8 : t8 = fun x => t5 x * t7 x := rfl
    let t9 : (Fin 6 → ℝ) → ℝ := fun x => t4 x - t8 x
    have h_t9 : t9 = fun x => t4 x - t8 x := rfl
    let t10 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i3) * x i2
    have h_t10 : t10 = fun x => rho (x i3) * x i2 := rfl
    let t11 : (Fin 6 → ℝ) → ℝ := fun x => n27 x * n25 x
    have h_t11 : t11 = fun x => n27 x * n25 x := rfl
    let t12 : (Fin 6 → ℝ) → ℝ := fun x => t11 x + fd43 x
    have h_t12 : t12 = fun x => t11 x + fd43 x := rfl
    let t13 : (Fin 6 → ℝ) → ℝ := fun x => t10 x * t12 x
    have h_t13 : t13 = fun x => t10 x * t12 x := rfl
    let t14 : (Fin 6 → ℝ) → ℝ := fun x => t9 x - t13 x
    have h_t14 : t14 = fun x => t9 x - t13 x := rfl
    let t15 : (Fin 6 → ℝ) → ℝ := fun x => 0 - t14 x
    have h_t15 : t15 = fun x => 0 - t14 x := rfl
    have hfT := fold_m_only_tail
      i1 i2 i3 accR3 hlR3 hinvR3 n25 n27 n29 fd42 fd43 fUp hg25 hg27 hg29 hg43 hg52 hg53
      hg56 hg59 hg62 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
      h_t0 h_t1 h_t2 h_t3 h_t4 h_t5 h_t6 h_t7 h_t8 h_t9 h_t10 h_t11 h_t12 h_t13 h_t14 h_t15
    refine ⟨t15, [t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ accR3, ?_, fun
      x => ?_⟩
    · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hf0 hfH) hfd42)
          hfd43) hfUp) hfr1) hfr2) hfr3) hfT
      simp only [List.append_assoc] at hall ⊢; exact hall
    · unfold mpPolyCore
      simp only [h_t15, h_t14, h_t13, h_t12, h_t11, h_t10, h_t9, h_t8, h_t7, h_t6, h_t5, h_t4, h_t3,
        h_t2, h_t1, h_t0,
        fUp, fd42, fd43, n29, n28, n27, n26, n25, n24, X1, X2, X3, X4, X5, X6, zero_sub]
  fin_cases slot
  · simpa [mkMOnlyNodes, cycPerm, mOnlyTarget] using hstep 0 1 2 3 4 5 (fun x =>
    by unfold sumX; ring)
  · simpa [mkMOnlyNodes, cycPerm, mOnlyTarget] using hstep 1 2 0 4 5 3 (fun x =>
    by unfold sumX; ring)
  · simpa [mkMOnlyNodes, cycPerm, mOnlyTarget] using hstep 2 0 1 5 3 4 (fun x =>
    by unfold sumX; ring)

theorem mOnly_pos_of_treeL2Plus (slot : Fin 3)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkMOnlyAdapter slot] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < mOnlyTarget slot x := by
  refine checkLpTreeL2Plus_single_sound (mkMOnlyAdapter slot) _ guard root ?_ ?_ symPairs tree hchk
  · intro _ _ nd h; unfold mkMOnlyAdapter mkMOnlyNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkMOnlyNodes slot
    exact ⟨ff, fs, hf, fun x _ => hff x⟩

/-! ### L2+ DAG 4: `mkMuNodes` (`M/u` weighted unimodality) -/

/-- Weighted dihedral correction polynomial with the specified cyclic edge ordering. -/
noncomputable def muTarget (slot : Fin 3) (cLin : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => muCore cLin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => muCore cLin (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => muCore cLin (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

private theorem fold_mu_polynomial_block
    (i1 i2 i3 i4 : Fin 6) (b b2 a2 a3 : Nat)
    (accD accM : List ((Fin 6 → ℝ) → ℝ)) (hlD : accD.length = b2)
    (h24 : 24 ≤ b) (ha2l : a2 < b) (ha3l : a3 < b)
    (hinvD : LpPreludeInv accD) (hinvM : LpPreludeInv accM)
    (goMD : ∀ m idx, idx < b → idxGetG (m ++ accD) idx = idxGetG accM idx)
    (fA2 fA3 X1 X2 X3 X4 : (Fin 6 → ℝ) → ℝ)
    (ha2 : idxGetG accM a2 = some fA2) (ha3 : idxGetG accM a3 = some fA3)
    (hX1 : X1 = fun x => x i1 * x i1) (hX2 : X2 = fun x => x i2 * x i2)
    (hX3 : X3 = fun x => x i3 * x i3) (hX4 : X4 = fun x => x i4 * x i4)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : (Fin 6 → ℝ) → ℝ)
    (h_d0 : d0 = fun x => X2 x - X3 x)
    (h_d1 : d1 = fun x => X2 x + X3 x)
    (h_d2 : d2 = fun x => X4 x * X4 x)
    (h_d3 : d3 = fun x => d0 x * d0 x)
    (h_d4 : d4 = fun x => d2 x - d3 x)
    (h_d5 : d5 = fun x => X1 x * d4 x)
    (h_d6 : d6 = fun x => fA2 x * fA2 x)
    (h_d7 : d7 = fun x => X2 x * d6 x)
    (h_d8 : d8 = fun x => d5 x - d7 x)
    (h_d9 : d9 = fun x => fA3 x * fA3 x)
    (h_d10 : d10 = fun x => X3 x * d9 x)
    (h_d11 : d11 = fun x => d8 x - d10 x)
    (h_d12 : d12 = fun x => fA2 x * fA3 x)
    (h_d13 : d13 = fun x => d1 x * d12 x)
    (h_d14 : d14 = fun x => d11 x + d13 x) :
    FoldI evalLpFunI
    [mk2 3 (6+i2.val) (6+i3.val), mk2 2 (6+i2.val) (6+i3.val), mk2 4 (6+i4.val) (6+i4.val),
     mk2 4 b2 b2, mk2 3 (b2+2) (b2+3), mk2 4 (6+i1.val) (b2+4), mk2 4 a2 a2,
     mk2 4 (6+i2.val) (b2+6), mk2 3 (b2+5) (b2+7), mk2 4 a3 a3, mk2 4 (6+i3.val) (b2+9),
     mk2 3 (b2+8) (b2+10), mk2 4 a2 a3, mk2 4 (b2+1) (b2+12), mk2 2 (b2+11) (b2+13)] accD
       =
    some ([d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ accD) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
      rfl))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [hinvD.hx i2, hinvD.hx i3, h_d0, hX2, hX3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ (6+i2.val) (by omega), hinvM.hx i2, goMD
    _ (6+i3.val) (by omega), hinvM.hx i3, h_d1, hX2, hX3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ (6+i4.val) (by omega), hinvM.hx i4,
    h_d2, hX4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2 = b2 + [].length from rfl, lp_st accD
    hlD d0 [d2, d1] [], h_d3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+2 = b2 + [d1, d0].length from rfl,
    lp_st accD hlD d2 [d3] _, show b2+3 = b2 + [d2, d1, d0].length from rfl, lp_hd accD hlD d3
    _, h_d4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ (6+i1.val) (by omega), hinvM.hx i1, show
    b2+4 = b2 + [d3, d2, d1, d0].length from rfl, lp_hd accD hlD d4 _, h_d5, hX1]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ a2 ha2l, ha2, h_d6]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ (6+i2.val) (by omega), hinvM.hx i2, show
    b2+6 = b2 + [d5, d4, d3, d2, d1, d0].length from rfl, lp_hd accD hlD d6 _, h_d7, hX2]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+5 = b2 + [d4, d3, d2, d1, d0].length
    from rfl, lp_st accD hlD d5 [d7, d6] _, show b2+7 = b2 + [d6, d5, d4, d3, d2, d1,
    d0].length from rfl, lp_hd accD hlD d7 _, h_d8]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ a3 ha3l, ha3, h_d9]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ (6+i3.val) (by omega), hinvM.hx i3, show
    b2+9 = b2 + [d8, d7, d6, d5, d4, d3, d2, d1, d0].length from rfl, lp_hd accD hlD d9 _,
    h_d10, hX3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+8 = b2 + [d7, d6, d5, d4, d3, d2, d1,
    d0].length from rfl, lp_st accD hlD d8 [d10, d9] _, show b2+10 = b2 + [d9, d8, d7, d6, d5,
    d4, d3, d2, d1, d0].length from rfl, lp_hd accD hlD d10 _, h_d11]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ a2 ha2l, ha2, goMD _ a3 ha3l,
    ha3, h_d12]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+1 = b2 + [d0].length from rfl, lp_st
    accD hlD d1 [d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2] _, show b2+12 = b2 + [d11,
    d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0].length from rfl, lp_hd accD hlD d12 _, h_d13]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+11 = b2 + [d10, d9, d8, d7, d6, d5,
    d4, d3, d2, d1, d0].length from rfl, lp_st accD hlD d11 [d13, d12] _, show b2+13 = b2 +
    [d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0].length from rfl, lp_hd accD hlD
    d13 _, h_d14]

private theorem fold_mu_radical_block
    (i2 i3 i4 : Fin 6) (b b2 u : Nat) (s0 s1 s2 s3 : OxI.QR)
    (accD accM : List ((Fin 6 → ℝ) → ℝ)) (hlD : accD.length = b2)
    (h24 : 24 ≤ b) (hul : u < b) (hinvM : LpPreludeInv accM)
    (fDel fU n2 X4 : (Fin 6 → ℝ) → ℝ)
    (hX4 : X4 = fun x => x i4 * x i4)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : (Fin 6 → ℝ) → ℝ)
    (d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 : (Fin 6 → ℝ) → ℝ)
    (accDm1 : List ((Fin 6 → ℝ) → ℝ))
    (hAcc : accDm1 = [d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ accD)
    (hlDm1 : accDm1.length = b2 + 15)
    (goMD1 : ∀ m idx, idx < b → idxGetG (m ++ accDm1) idx = idxGetG accM idx)
    (hgDel : idxGetG accDm1 (b + 3 + 14) = some fDel)
    (hgn2D : ∀ m, idxGetG (m ++ accD) (b + 2) = some n2)
    (hu : idxGetG accM u = some fU)
    (h_d15 : d15 = fun x => Real.sqrt (fDel x))
    (h_d16 : d16 = fun x => x i4 * X4 x)
    (h_d17 : d17 = fun x => 2 * n2 x)
    (h_d18 : d18 = fun x => (fU x)⁻¹)
    (h_d19 : d19 = fun x => d17 x * d18 x)
    (h_d20 : d20 = fun x => x i2 * x i3)
    (h_d21 : d21 = fun x => d20 x * fU x)
    (h_d22 : d22 = fun x => d16 x * d15 x)
    (h_d23 : d23 = fun x => (d22 x)⁻¹)
    (h_d24 : d24 = fun x => d14 x * d23 x)
    (h_d25 : d25 = fun x => d21 x * d24 x) :
    FoldI evalLpFunI
    [mks (b+3+14) s0 s1 s2 s3, mk2 4 i4.val (6+i4.val), mk2 4 14 (b+2), mk2 5 u 0,
     mk2 4 (b2+17) (b2+18), mk2 4 i2.val i3.val, mk2 4 (b2+20) u, mk2 4 (b2+16) (b2+15),
     mk2 5 (b2+22) 0, mk2 4 (b2+14) (b2+23), mk2 4 (b2+21) (b2+24)] accDm1 =
        some ([d25, d24, d23, d22, d21, d20, d19, d18, d17, d16, d15] ++ accDm1) := by
  have hprev : idxGetG accDm1 (b2 + 14) = some d14 := by
    rw [hAcc, show b2 + 14 = b2 + [d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1,
      d0].length from rfl]
    exact lp_hd accD hlD d14 _
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
      (fold_cons_app ?_ rfl))))))))))
  · simp only [evalLpFunI, evalLpFun, mks]; rw [hgDel, h_d15]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD1 _ i4.val (by omega), hinvM.hy i4, goMD1 _
    (6+i4.val) (by omega), hinvM.hx i4, h_d16, hX4]
  · simp only [evalLpFunI, evalLpFun, mk2]
    rw [goMD1 _ 14 (by omega), hinvM.hc2, show [d16, d15] ++ accDm1 =
      ([d16, d15] ++ [d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0]) ++ accD by
        rw [hAcc, List.append_assoc], hgn2D _, h_d17]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD1 _ u hul, hu, h_d18]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+17 = b2 + 15 + [d16, d15].length from
    by simp, lp_st accDm1 hlDm1 d17 [d18] _, show b2+18 = b2 + 15 + [d17, d16, d15].length
    from by simp, lp_hd accDm1 hlDm1 d18 _, h_d19]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD1 _ i2.val (by omega), hinvM.hy i2, goMD1 _
    i3.val (by omega), hinvM.hy i3, h_d20]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+20 = b2 + 15 + [d19, d18, d17, d16,
    d15].length from by simp, lp_hd accDm1 hlDm1 d20 _, goMD1 _ u hul, hu, h_d21]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+16 = b2 + 15 + [d15].length from by
    simp, lp_st accDm1 hlDm1 d16 [d21, d20, d19, d18, d17] _, show b2+15 = b2 + 15 + [].length
    from by simp, lp_st accDm1 hlDm1 d15 [d21, d20, d19, d18, d17, d16] [], h_d22]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+22 = b2 + 15 + [d21, d20, d19, d18,
    d17, d16, d15].length from by simp, lp_hd accDm1 hlDm1 d22 _, h_d23]
  · simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append _ accDm1 (b2+14) (by omega), hprev,
        show b2+23 = b2 + 15 + [d22, d21, d20, d19, d18, d17, d16, d15].length from by simp,
          lp_hd accDm1 hlDm1 d23 _, h_d24]
  · simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b2+21 = b2 + 15 + [d20, d19, d18, d17, d16, d15].length from by simp, lp_st
      accDm1 hlDm1 d21 [d24, d23, d22] _,
        show b2+24 = b2 + 15 + [d23, d22, d21, d20, d19, d18, d17, d16, d15].length from by
          simp, lp_hd accDm1 hlDm1 d24 _, h_d25]

private theorem qrToQ_zero_pair : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
  norm_num [qrToQ_eq_real]

private theorem qrToQ_real_zero_of_num_zero {q : OxI.QR} (h : q.n = 0) :
    (qrToQ q : ℝ) = 0 := by
  rw [qrToQ_eq_real, h]
  simp

private theorem qrToQ_real_ne_zero_of_num_ne_zero {q : OxI.QR} (h : q.n ≠ 0) :
    (qrToQ q : ℝ) ≠ 0 := by
  rw [qrToQ_eq_real]
  apply div_ne_zero
  · exact_mod_cast h
  · positivity

theorem fold_mkMuNodes (slot : Fin 3) (cLin s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkMuNodes slot cLin s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, ff x = muTarget slot (qrToQ cLin : ℝ) x) := by
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6) (m : MMpLayout) (accM : List ((Fin 6 → ℝ) → ℝ)),
      MMpInv i1 i2 i3 i4 i5 i6 (fun x => rho (x i1)) (fun x => rho (x i2)) (fun x => rho (x i3)) m
        accM →
      m.a1 < m.nextBase → m.a2 < m.nextBase → m.a3 < m.nextBase → m.u < m.nextBase → m.up <
        m.nextBase →
      m.idxM < m.nextBase → m.idxMp < m.nextBase →
      let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val; let x4 := 6 + i4.val
      let b := m.nextBase
      let bMuNum : List (OxI.NNode 6) := [mk2 4 m.idxM m.up, mk2 4 m.idxMp m.u, mk2 3 b (b+1)]
      let tail : List (OxI.NNode 6) :=
        if cLin.n == 0 then bMuNum
        else
          let b1 := b + 3
          let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b1
          let delIdx := b1 + 14
          let b2 := b1 + 15
          let bDm : List (OxI.NNode 6) := [
            mk2 3 x2 x3, mk2 2 x2 x3, mk2 4 x4 x4, mk2 4 b2 b2, mk2 3 (b2+2) (b2+3),
            mk2 4 x1 (b2+4), mk2 4 m.a2 m.a2, mk2 4 x2 (b2+6), mk2 3 (b2+5) (b2+7),
            mk2 4 m.a3 m.a3, mk2 4 x3 (b2+9), mk2 3 (b2+8) (b2+10), mk2 4 m.a2 m.a3,
            mk2 4 (b2+1) (b2+12), mk2 2 (b2+11) (b2+13), mks delIdx s0 s1 s2 s3,
            mk2 4 i4.val x4, mk2 4 14 (b+2), mk2 5 m.u 0, mk2 4 (b2+17) (b2+18),
            mk2 4 i2.val i3.val, mk2 4 (b2+20) m.u, mk2 4 (b2+16) (b2+15), mk2 5 (b2+22) 0,
            mk2 4 (b2+14) (b2+23), mk2 4 (b2+21) (b2+24)]
          let b3 := b2 + 26
          let bSc := scaleBlock cLin (b2+25) b3
          let rhsIdx := scaleIdx cLin (b2+25) b3
          bMuNum ++ bDel ++ bDm ++ bSc ++ [mk2 2 (b2+19) rhsIdx]
      ∃ ff fs, FoldI evalLpFunI tail accM = some (ff :: fs) ∧
        (∀ x, ff x = muCore (qrToQ cLin : ℝ) (x i1) (x i2) (x i3) (x i4) (x i5) (x i6)) := by
    intro i1 i2 i3 i4 i5 i6 m accM hinv ha1l ha2l ha3l hul hupl hMl hMpl
    set b := m.nextBase
    have hlM : accM.length = b := hinv.hlenM
    have h24 : 24 ≤ b := hlM ▸ hinv.hlen
    set fM : (Fin 6 → ℝ) → ℝ := fun x => mPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1) (x
      i2) (x i3) (x i4) (x i5) (x i6)
    set fMp : (Fin 6 → ℝ) → ℝ := fun x => mpPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1)
      (x i2) (x i3) (x i4) (x i5) (x i6)
    set fA1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4
    set fA2 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5
    set fA3 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6
    set fU : (Fin 6 → ℝ) → ℝ := fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - fA1 x * fA1 x
    set fUp : (Fin 6 → ℝ) → ℝ := fun x => 2 * fA1 x
    set n0 : (Fin 6 → ℝ) → ℝ := fun x => fM x * fUp x
    set n1 : (Fin 6 → ℝ) → ℝ := fun x => fMp x * fU x
    set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x - n1 x
    have hfMu : FoldI evalLpFunI [mk2 4 m.idxM m.up, mk2 4 m.idxMp m.u, mk2 3 b (b+1)] accM =
        some (n2 :: [n1, n0] ++ accM) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl))
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hM, hinv.hup]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append [n0] accM m.idxMp (by omega),
        hinv.hMp, idxGetG_append [n0] accM m.u (by omega), hinv.hu]
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show b+1 = accM.length + [n0].length from by simp [hlM], get_head_lp n1 [n0] accM,
            show b = accM.length + [].length from by simp [hlM], get_in_m_lp [n1] [] accM n0]
    by_cases hz : (cLin.n == 0) = true
    · simp only [hz, ↓reduceIte]
      have hc0 := qrToQ_real_zero_of_num_zero (show cLin.n = 0 by simpa using hz)
      refine ⟨n2, [n1, n0] ++ accM, hfMu, fun x => ?_⟩
      simp only [muCore, hc0, ↓reduceIte, n2, n1, n0, fM, fMp, fU, fUp, fA1]
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hcne := qrToQ_real_ne_zero_of_num_ne_zero (show cLin.n ≠ 0 by simpa using hnz)
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      set acc1 := (n2 :: [n1, n0]) ++ accM
      have hinv1 : LpPreludeInv acc1 := hinv.toLpPreludeInv.append _
      have hl1 : acc1.length = b + 3 := by simp [acc1, hlM]
      have goM : ∀ idx, idx < b → idxGetG acc1 idx = idxGetG accM idx := fun idx h => idxGetG_append
        _ accM idx (by omega)
      obtain ⟨fDel, mDel, hfDel, hlDel, hfDel_eq⟩ := fold_deltaFromABlock (6+i1.val) (6+i2.val)
        (6+i3.val) m.a1 m.a2 m.a3 acc1
        (fun x => x i1 * x i1) (fun x => x i2 * x i2) (fun x => x i3 * x i3) fA1 fA2 fA3 hinv1
        (hinv1.hx i1) (by omega) (hinv1.hx i2) (by omega) (hinv1.hx i3) (by omega)
        (by rw [goM _ ha1l, hinv.ha1]) (by omega) (by rw [goM _ ha2l, hinv.ha2]) (by omega)
        (by rw [goM _ ha3l, hinv.ha3]) (by omega)
      rw [hl1] at hfDel
      have hfDel_clean : ∀ x, fDel x = deltaY (x i1) (x i2) (x i3) (x i4) (x i5) (x i6) := by
        intro x; rw [hfDel_eq x]; unfold deltaY deltaX; simp only [fA1, fA2, fA3]; ring
      set accD := (fDel :: mDel) ++ acc1
      have hinvD : LpPreludeInv accD := hinv1.append _
      have hlD : accD.length = b + 3 + 15 := by simp [accD, hlDel, hl1]; omega
      set b2 := b + 3 + 15
      have goMD : ∀ m idx, idx < b → idxGetG (m ++ accD) idx = idxGetG accM idx := fun m idx h => by
        have hm : m ++ accD = (m ++ (fDel :: mDel) ++ [n2, n1, n0]) ++ accM := by simp [accD, acc1,
          List.append_assoc]
        rw [hm, idxGetG_append _ accM idx (by omega)]
      have hgDelD : ∀ m, idxGetG (m ++ accD) (b + 3 + 14) = some fDel := fun m => by
        rw [idxGetG_append m accD _ (by omega), show b + 3 + 14 = acc1.length + mDel.length from by
          simp [hl1, hlDel]]
        exact get_head_lp fDel mDel acc1
      have hgn2D : ∀ m, idxGetG (m ++ accD) (b + 2) = some n2 := fun m => by
        rw [idxGetG_append m accD _ (by omega), idxGetG_append (fDel :: mDel) acc1 _ (by omega),
            show b + 2 = accM.length + [n1, n0].length from by simp [hlM]]
        exact get_head_lp n2 [n1, n0] accM
      set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
      set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
      set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
      set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
      obtain ⟨d0, h_d0⟩ := opaque_fn (fun x => X2 x - X3 x)
      obtain ⟨d1, h_d1⟩ := opaque_fn (fun x => X2 x + X3 x)
      obtain ⟨d2, h_d2⟩ := opaque_fn (fun x => X4 x * X4 x)
      obtain ⟨d3, h_d3⟩ := opaque_fn (fun x => d0 x * d0 x)
      obtain ⟨d4, h_d4⟩ := opaque_fn (fun x => d2 x - d3 x)
      obtain ⟨d5, h_d5⟩ := opaque_fn (fun x => X1 x * d4 x)
      obtain ⟨d6, h_d6⟩ := opaque_fn (fun x => fA2 x * fA2 x)
      obtain ⟨d7, h_d7⟩ := opaque_fn (fun x => X2 x * d6 x)
      obtain ⟨d8, h_d8⟩ := opaque_fn (fun x => d5 x - d7 x)
      obtain ⟨d9, h_d9⟩ := opaque_fn (fun x => fA3 x * fA3 x)
      obtain ⟨d10, h_d10⟩ := opaque_fn (fun x => X3 x * d9 x)
      obtain ⟨d11, h_d11⟩ := opaque_fn (fun x => d8 x - d10 x)
      obtain ⟨d12, h_d12⟩ := opaque_fn (fun x => fA2 x * fA3 x)
      obtain ⟨d13, h_d13⟩ := opaque_fn (fun x => d1 x * d12 x)
      obtain ⟨d14, h_d14⟩ := opaque_fn (fun x => d11 x + d13 x)
      obtain ⟨d15, h_d15⟩ := opaque_fn (fun x => Real.sqrt (fDel x))
      obtain ⟨d16, h_d16⟩ := opaque_fn (fun x => x i4 * X4 x)
      obtain ⟨d17, h_d17⟩ := opaque_fn (fun x => 2 * n2 x)
      obtain ⟨d18, h_d18⟩ := opaque_fn (fun x => (fU x)⁻¹)
      obtain ⟨d19, h_d19⟩ := opaque_fn (fun x => d17 x * d18 x)
      obtain ⟨d20, h_d20⟩ := opaque_fn (fun x => x i2 * x i3)
      obtain ⟨d21, h_d21⟩ := opaque_fn (fun x => d20 x * fU x)
      obtain ⟨d22, h_d22⟩ := opaque_fn (fun x => d16 x * d15 x)
      obtain ⟨d23, h_d23⟩ := opaque_fn (fun x => (d22 x)⁻¹)
      obtain ⟨d24, h_d24⟩ := opaque_fn (fun x => d14 x * d23 x)
      obtain ⟨d25, h_d25⟩ := opaque_fn (fun x => d21 x * d24 x)
      set mDm1 := [d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0]
      set mDm2 := [d25, d24, d23, d22, d21, d20, d19, d18, d17, d16, d15]
      have hfDm1 := fold_mu_polynomial_block
        i1 i2 i3 i4 b b2 m.a2 m.a3 accD accM hlD h24 ha2l ha3l hinvD hinv.toLpPreludeInv goMD
        fA2 fA3 X1 X2 X3 X4 hinv.ha2 hinv.ha3 rfl rfl rfl rfl
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14
        h_d0 h_d1 h_d2 h_d3 h_d4 h_d5 h_d6 h_d7 h_d8 h_d9 h_d10 h_d11 h_d12 h_d13 h_d14
      set accDm1 := mDm1 ++ accD
      have hlDm1 : accDm1.length = b2 + 15 := by simp [accDm1, mDm1, hlD, b2]
      have goMD1 : ∀ m idx, idx < b → idxGetG (m ++ accDm1) idx = idxGetG accM idx := fun m idx h =>
        by
        rw [show m ++ accDm1 = (m ++ mDm1) ++ accD by simp [accDm1, List.append_assoc]]; exact goMD
          _ idx h
      have hfDm2 := fold_mu_radical_block
        i2 i3 i4 b b2 m.u s0 s1 s2 s3 accD accM hlD h24 hul hinv.toLpPreludeInv fDel fU n2 X4 rfl
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18
        d19 d20 d21 d22 d23 d24 d25 accDm1 rfl hlDm1 goMD1 (hgDelD mDm1) hgn2D hinv.hu
        h_d15 h_d16 h_d17 h_d18 h_d19 h_d20 h_d21 h_d22 h_d23 h_d24 h_d25
      set accDm := mDm2 ++ accDm1
      have hinvDm : LpPreludeInv accDm := (hinvD.append mDm1).append mDm2
      have hlDm : accDm.length = b2 + 26 := by simp [accDm, mDm2, hlDm1]
      have hgd25 : idxGetG accDm (b2 + 25) = some d25 := by
        rw [show b2 + 25 = b2 + 15 + [d24, d23, d22, d21, d20, d19, d18, d17, d16, d15].length from
          by simp]; exact lp_hd accDm1 hlDm1 d25 _
      have hgd19 : idxGetG accDm (b2 + 19) = some d19 := by
        rw [show b2 + 19 = b2 + 15 + [d18, d17, d16, d15].length from by simp]; exact lp_st accDm1
          hlDm1 d19 [d25, d24, d23, d22, d21, d20] _
      obtain ⟨fRhs, mSc, hfSc, hlSc, hgRhs, hfRhs_eq⟩ := fold_scaleBlock cLin (b2 + 25) accDm d25
        hinvDm hgd25 (by omega)
      rw [hlDm] at hfSc hgRhs
      set accSc := mSc ++ accDm
      have hgLhsSc : idxGetG accSc (b2 + 19) = some d19 := by rw [idxGetG_append mSc accDm (b2 + 19)
        (by omega), hgd19]
      set fOut : (Fin 6 → ℝ) → ℝ := fun x => d19 x + fRhs x
      have hfOut : FoldI evalLpFunI [mk2 2 (b2+19) (scaleIdx cLin (b2+25) (b2+26))] accSc = some
        (fOut :: accSc) := by
        refine fold_cons_eq ?_ rfl
        simp only [evalLpFunI, evalLpFun, mk2]; rw [hgLhsSc, hgRhs]
      refine ⟨fOut, accSc, ?_, fun x => ?_⟩
      · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        (fold_append_chain hfMu hfDel) hfDm1) hfDm2) hfSc) hfOut
        simp only [List.append_assoc] at hall ⊢; exact hall
      · simp only [muCore, hcne, ↓reduceIte, fOut, hfRhs_eq x, h_d25, h_d24, h_d23, h_d22, h_d21,
        h_d20,
          h_d19, h_d18, h_d17, h_d16, h_d15, h_d14, h_d13, h_d12, h_d11, h_d10, h_d9, h_d8, h_d7,
            h_d6,
          h_d5, h_d4, h_d3, h_d2, h_d1, h_d0, hfDel_clean x, n2, n1, n0, fM, fMp, fU, fUp, fA1, fA2,
            fA3, X1, X2, X3, X4]
  fin_cases slot
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 0 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 0 1 2 3 4 5 (mMpBlock 0 ⟨0, 0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [muTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT
    unfold mkMuNodes cycPerm; dsimp only; by_cases hz : (cLin.n == 0) = true <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 1 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 1 2 0 4 5 3 (mMpBlock 1 ⟨0, 0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [muTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT
    unfold mkMuNodes cycPerm; dsimp only; by_cases hz : (cLin.n == 0) = true <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 2 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 2 0 1 5 3 4 (mMpBlock 2 ⟨0, 0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [muTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT
    unfold mkMuNodes cycPerm; dsimp only; by_cases hz : (cLin.n == 0) = true <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall

theorem mu_pos_of_treeL2Plus (slot : Fin 3) (cLin : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkMuAdapter slot cLin] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < muTarget slot (qrToQ cLin : ℝ) x := by
  refine checkLpTreeL2Plus_single_sound (mkMuAdapter slot cLin) _ guard root ?_ ?_ symPairs tree
    hchk
  · have hvoc : ∀ s0 s1 s2 s3 nd, nd ∈ mkMuNodes slot cLin s0 s1 s2 s3 → nd.op ≤ 7 ∨ nd.op = 11 :=
    by
      intro s0 s1 s2 s3 nd h; unfold mkMuNodes at h; dsimp only at h
      split_ifs at h
      · simp only [List.mem_append] at h
        rcases h with ((h | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
          <;> simp
      · simp only [List.mem_append] at h
        rcases h with ((((((h | h) | h) | h) | h) | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
          <;> simp
        · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
        · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with
            rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
            rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        · exact vocab_scaleBlock _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    intro _ sqrts nd h; unfold mkMuAdapter at h
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [] => exact hvoc ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ nd h
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [s0, s1, s2, s3] => exact hvoc s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkMuAdapter at hne ⊢
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin s0 s1 s2 s3
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

/-! ### L2+ DAG 5: `mkUy2Nodes` (`u/y4^2` weighted unimodality) -/

/-- Triangle-discriminant derivative target with the specified cyclic edge ordering. -/
noncomputable def uy2Target (slot : Fin 3) (cLin : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => uy2Core cLin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => uy2Core cLin (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => uy2Core cLin (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

private theorem fold_uy2_correction_block
    (i2 i3 i4 : Fin 6) (b b3 : Nat) (s0 s1 s2 s3 : OxI.QR)
    (accC accM : List ((Fin 6 → ℝ) → ℝ)) (hlC : accC.length = b3)
    (h24 : 24 ≤ b) (hinvC : LpPreludeInv accC) (hinvM : LpPreludeInv accM)
    (goMC : ∀ m idx, idx < b → idxGetG (m ++ accC) idx = idxGetG accM idx)
    (fDel X4 : (Fin 6 → ℝ) → ℝ)
    (hX4 : X4 = fun x => x i4 * x i4)
    (hgDelC : ∀ m, idxGetG (m ++ accC) (b + 14) = some fDel)
    (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : (Fin 6 → ℝ) → ℝ)
    (h_t0 : t0 = fun x => x i2 * x i2 - x i3 * x i3)
    (h_t1 : t1 = fun x => X4 x * X4 x)
    (h_t2 : t2 = fun x => t0 x * t0 x)
    (h_t3 : t3 = fun x => t1 x - t2 x)
    (h_t4 : t4 = fun x => Real.sqrt (fDel x))
    (h_t5 : t5 = fun x => x i2 * x i3)
    (h_t6 : t6 = fun x => (x i4)⁻¹)
    (h_t7 : t7 = fun x => t3 x * t6 x)
    (h_t8 : t8 = fun x => t5 x * t7 x)
    (h_t9 : t9 = fun x => t8 x * t4 x) :
    FoldI evalLpFunI
    [mk2 3 (6+i2.val) (6+i3.val), mk2 4 (6+i4.val) (6+i4.val), mk2 4 b3 b3, mk2 3 (b3+1)
        (b3+2),
     mks (b+14) s0 s1 s2 s3, mk2 4 i2.val i3.val, mk2 5 i4.val 0, mk2 4 (b3+3) (b3+6),
     mk2 4 (b3+5) (b3+7), mk2 4 (b3+8) (b3+4)] accC =
      some ([t9, t8, t7, t6, t5, t4, t3, t2, t1, t0] ++ accC) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
      rfl)))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [hinvC.hx i2, hinvC.hx i3, h_t0]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMC _ (6+i4.val) (by omega), hinvM.hx i4,
    h_t1, hX4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3 = b3 + [].length from rfl, lp_st accC
    hlC t0 [t1] [], h_t2]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3+1 = b3 + [t0].length from rfl, lp_st
    accC hlC t1 [t2] _, show b3+2 = b3 + [t1, t0].length from rfl, lp_hd accC hlC t2 _, h_t3]
  · simp only [evalLpFunI, evalLpFun, mks]
    rw [hgDelC _, h_t4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMC _ i2.val (by omega), hinvM.hy i2, goMC _
    i3.val (by omega), hinvM.hy i3, h_t5]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMC _ i4.val (by omega), hinvM.hy i4, h_t6]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3+3 = b3 + [t2, t1, t0].length from rfl,
    lp_st accC hlC t3 [t6, t5, t4] _, show b3+6 = b3 + [t5, t4, t3, t2, t1, t0].length from
    rfl, lp_hd accC hlC t6 _, h_t7]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3+5 = b3 + [t4, t3, t2, t1, t0].length
    from rfl, lp_st accC hlC t5 [t7, t6] _, show b3+7 = b3 + [t6, t5, t4, t3, t2, t1,
    t0].length from rfl, lp_hd accC hlC t7 _, h_t8]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3+8 = b3 + [t7, t6, t5, t4, t3, t2, t1,
    t0].length from rfl, lp_hd accC hlC t8 _, show b3+4 = b3 + [t3, t2, t1, t0].length from
    rfl, lp_st accC hlC t4 [t8, t7, t6, t5] _, h_t9]

private theorem fold_uy2_core_block
    (i4 : Fin 6) (b b2 idxM idxMp : Nat) (accDp accM : List ((Fin 6 → ℝ) → ℝ))
    (h24 : 24 ≤ b) (hlDp_eq : accDp.length = b2) (hinv : LpPreludeInv accM)
    (hMl : idxM < b) (hMpl : idxMp < b)
    (goM : ∀ mm idx, idx < b → idxGetG (mm ++ accDp) idx = idxGetG accM idx)
    (fDel fDp X4 fM fMp : (Fin 6 → ℝ) → ℝ) (hX4 : X4 = fun x => x i4 * x i4)
    (hgDel : ∀ mm, idxGetG (mm ++ accDp) (b + 14) = some fDel)
    (hgDp : ∀ mm, idxGetG (mm ++ accDp) (b + 15 + 8) = some fDp)
    (hM : idxGetG accM idxM = some fM) (hMp : idxGetG accM idxMp = some fMp)
    (c0 c1 c2 c3 c4 c5 c6 c7 : (Fin 6 → ℝ) → ℝ)
    (h_c0 : c0 = fun x => (fDel x)⁻¹)
    (h_c1 : c1 = fun x => fDp x * c0 x)
    (h_c2 : c2 = fun x => X4 x * c1 x)
    (h_c3 : c3 = fun x => 1 + c2 x)
    (h_c4 : c4 = fun x => fM x * c3 x)
    (h_c5 : c5 = fun x => 2 * X4 x)
    (h_c6 : c6 = fun x => c5 x * fMp x)
    (h_c7 : c7 = fun x => c4 x - c6 x) :
    FoldI evalLpFunI
        [mk2 5 (b+14) 0, mk2 4 (b+15+8) b2, mk2 4 (6+i4.val) (b2+1), mk2 2 13 (b2+2),
         mk2 4 idxM (b2+3), mk2 4 14 (6+i4.val), mk2 4 (b2+5) idxMp, mk2 3 (b2+4) (b2+6)] accDp
           =
        some ([c7, c6, c5, c4, c3, c2, c1, c0] ++ accDp) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl)))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show accDp = [] ++ accDp from rfl, hgDel [],
    h_c0]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgDp _, show b2 = b2 + [].length from rfl, lp_hd
    accDp hlDp_eq c0 [], h_c1]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ (6+i4.val) (by omega), hinv.hx i4, show
    b2+1 = b2 + [c0].length from rfl, lp_hd accDp hlDp_eq c1 _, h_c2, hX4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ 13 (by omega), hinv.hc1, show b2+2 = b2 +
    [c1, c0].length from rfl, lp_hd accDp hlDp_eq c2 _, h_c3]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ idxM hMl, hM, show b2+3 = b2 + [c2,
    c1, c0].length from rfl, lp_hd accDp hlDp_eq c3 _, h_c4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ 14 (by omega), hinv.hc2, goM _ (6+i4.val)
    (by omega), hinv.hx i4, h_c5, hX4]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+5 = b2 + [c4, c3, c2, c1, c0].length
    from rfl, lp_hd accDp hlDp_eq c5 _, goM _ idxMp hMpl, hMp, h_c6]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+4 = b2 + [c3, c2, c1, c0].length from
    rfl, lp_st accDp hlDp_eq c4 [c6, c5] _, show b2+6 = b2 + [c5, c4, c3, c2, c1, c0].length
    from rfl, lp_hd accDp hlDp_eq c6 _, h_c7]

theorem fold_mkUy2Nodes (slot : Fin 3) (cLin s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkUy2Nodes slot cLin s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, ff x = uy2Target slot (qrToQ cLin : ℝ) x) := by
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6)
      (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
        + x i6 * x i6 = sumX x)
      (m : MMpLayout) (accM : List ((Fin 6 → ℝ) → ℝ)),
      MMpInv i1 i2 i3 i4 i5 i6 (fun x => rho (x i1)) (fun x => rho (x i2)) (fun x => rho (x i3)) m
        accM →
      m.a1 < m.nextBase → m.a2 < m.nextBase → m.a3 < m.nextBase → m.idxS < m.nextBase →
      m.idxM < m.nextBase → m.idxMp < m.nextBase →
      let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
      let x4 := 6 + i4.val; let x5 := 6 + i5.val; let x6 := 6 + i6.val
      let b := m.nextBase
      let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b
      let delIdx := b + 14; let b1 := b + 15
      let bDp := d4Block x1 x2 x3 x4 x5 x6 m.idxS b1
      let dpIdx := b1 + 8; let b2 := b1 + 9
      let bCore : List (OxI.NNode 6) := [
        mk2 5 delIdx 0, mk2 4 dpIdx b2, mk2 4 x4 (b2+1), mk2 2 13 (b2+2),
        mk2 4 m.idxM (b2+3), mk2 4 14 x4, mk2 4 (b2+5) m.idxMp, mk2 3 (b2+4) (b2+6)]
      let tail : List (OxI.NNode 6) :=
        if cLin.n == 0 then bDel ++ bDp ++ bCore
        else
          let b3 := b2 + 8
          let bCT : List (OxI.NNode 6) := [
            mk2 3 x2 x3, mk2 4 x4 x4, mk2 4 b3 b3, mk2 3 (b3+1) (b3+2), mks delIdx s0 s1 s2 s3,
            mk2 4 i2.val i3.val, mk2 5 i4.val 0, mk2 4 (b3+3) (b3+6), mk2 4 (b3+5) (b3+7), mk2 4
              (b3+8) (b3+4)]
          let b4 := b3 + 10
          let twoCLin : OxI.QR := if (cLin.d + 1) % 2 == 0 then ⟨cLin.n, (cLin.d + 1) / 2 - 1⟩ else
            ⟨2 * cLin.n, cLin.d⟩
          let bSc := scaleBlock twoCLin (b3 + 9) b4
          bDel ++ bDp ++ bCore ++ bCT ++ bSc ++ [mk2 2 (b2 + 7) (scaleIdx twoCLin (b3 + 9) b4)]
      ∃ ff fs, FoldI evalLpFunI tail accM = some (ff :: fs) ∧
        (∀ x, ff x = uy2Core (qrToQ cLin : ℝ) (x i1) (x i2) (x i3) (x i4) (x i5) (x i6)) := by
    intro i1 i2 i3 i4 i5 i6 hpermS m accM hinv ha1l ha2l ha3l hSl hMl hMpl
    set b := m.nextBase
    have hlM : accM.length = b := hinv.hlenM
    have h24 : 24 ≤ b := by rw [← hlM]; exact hinv.hlen
    set fA1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4
    set fA2 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5
    set fA3 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6
    set fM : (Fin 6 → ℝ) → ℝ := fun x => mPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1) (x
      i2) (x i3) (x i4) (x i5) (x i6)
    set fMp : (Fin 6 → ℝ) → ℝ := fun x => mpPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1)
      (x i2) (x i3) (x i4) (x i5) (x i6)
    obtain ⟨fDel, mDel, hfDel, hlDel, hfDel_eq⟩ := fold_deltaFromABlock (6+i1.val) (6+i2.val)
      (6+i3.val) m.a1 m.a2 m.a3 accM
      (fun x => x i1 * x i1) (fun x => x i2 * x i2) (fun x => x i3 * x i3) fA1 fA2 fA3
        hinv.toLpPreludeInv
      (hinv.hx i1) (by omega) (hinv.hx i2) (by omega) (hinv.hx i3) (by omega)
      hinv.ha1 (by omega) hinv.ha2 (by omega) hinv.ha3 (by omega)
    rw [hlM] at hfDel
    have hfDel_clean : ∀ x, fDel x = deltaY (x i1) (x i2) (x i3) (x i4) (x i5) (x i6) := by
      intro x; rw [hfDel_eq x]; unfold deltaY deltaX; simp only [fA1, fA2, fA3]; ring
    set accD := (fDel :: mDel) ++ accM
    have hinvD : LpPreludeInv accD := hinv.toLpPreludeInv.append _
    have hlD : accD.length = b + 15 := by simp [accD, hlDel, hlM]; omega
    obtain ⟨mDp, hfDp, hlDp⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 m.idxS accD hinvD
      (by rw [idxGetG_append _ accM m.idxS (by omega), hinv.hS]) (by omega) hpermS
    rw [hlD] at hfDp
    set fDp : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 *
      x i4) (x i5 * x i5) (x i6 * x i6)
    set accDp := (fDp :: mDp) ++ accD
    have hinvDp : LpPreludeInv accDp := hinvD.append _
    have hlDp_eq : accDp.length = b + 15 + 9 := by simp [accDp, hlDp, hlD]; omega
    set b2 := b + 15 + 9
    have goM : ∀ mm idx, idx < b → idxGetG (mm ++ accDp) idx = idxGetG accM idx := fun mm idx h =>
      by
      have hm : mm ++ accDp = (mm ++ (fDp :: mDp) ++ (fDel :: mDel)) ++ accM := by simp [accDp,
        accD, List.append_assoc]
      rw [hm, idxGetG_append _ accM idx (by omega)]
    have hgDel : ∀ mm, idxGetG (mm ++ accDp) (b + 14) = some fDel := fun mm => by
      rw [show mm ++ accDp = (mm ++ (fDp :: mDp)) ++ accD by simp [accDp, List.append_assoc],
          idxGetG_append _ accD _ (by omega), show b + 14 = accM.length + mDel.length from by simp
            [hlM, hlDel]]
      exact get_head_lp fDel mDel accM
    have hgDp : ∀ mm, idxGetG (mm ++ accDp) (b + 15 + 8) = some fDp := fun mm => by
      rw [idxGetG_append mm accDp _ (by omega), show b + 15 + 8 = accD.length + mDp.length from by
        simp [hlD, hlDp]]
      exact get_head_lp fDp mDp accD
    set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
    let c0 : (Fin 6 → ℝ) → ℝ := fun x => (fDel x)⁻¹
    have h_c0 : c0 = fun x => (fDel x)⁻¹ := rfl
    let c1 : (Fin 6 → ℝ) → ℝ := fun x => fDp x * c0 x
    have h_c1 : c1 = fun x => fDp x * c0 x := rfl
    let c2 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * c1 x
    have h_c2 : c2 = fun x => X4 x * c1 x := rfl
    let c3 : (Fin 6 → ℝ) → ℝ := fun x => 1 + c2 x
    have h_c3 : c3 = fun x => 1 + c2 x := rfl
    let c4 : (Fin 6 → ℝ) → ℝ := fun x => fM x * c3 x
    have h_c4 : c4 = fun x => fM x * c3 x := rfl
    let c5 : (Fin 6 → ℝ) → ℝ := fun x => 2 * X4 x
    have h_c5 : c5 = fun x => 2 * X4 x := rfl
    let c6 : (Fin 6 → ℝ) → ℝ := fun x => c5 x * fMp x
    have h_c6 : c6 = fun x => c5 x * fMp x := rfl
    let c7 : (Fin 6 → ℝ) → ℝ := fun x => c4 x - c6 x
    have h_c7 : c7 = fun x => c4 x - c6 x := rfl
    set mCore := [c7, c6, c5, c4, c3, c2, c1, c0]
    have hfCore := fold_uy2_core_block
      i4 b b2 m.idxM m.idxMp accDp accM h24 hlDp_eq hinv.toLpPreludeInv hMl hMpl goM
      fDel fDp X4 fM fMp rfl hgDel hgDp hinv.hM hinv.hMp c0 c1 c2 c3 c4 c5 c6 c7
      h_c0 h_c1 h_c2 h_c3 h_c4 h_c5 h_c6 h_c7
    by_cases hz : (cLin.n == 0) = true
    · simp only [hz, ↓reduceIte]
      have hc0 := qrToQ_real_zero_of_num_zero (show cLin.n = 0 by simpa using hz)
      refine ⟨c7, [c6, c5, c4, c3, c2, c1, c0] ++ accDp, ?_, fun x => ?_⟩
      · have hall := fold_append_chain (fold_append_chain hfDel hfDp) hfCore
        simp only [List.append_assoc] at hall ⊢; exact hall
      · simp only [uy2Core, hc0, ↓reduceIte, h_c7, h_c6, h_c5, h_c4, h_c3, h_c2, h_c1, h_c0,
        hfDel_clean x, fDp, fM, fMp, X4]
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hcne := qrToQ_real_ne_zero_of_num_ne_zero (show cLin.n ≠ 0 by simpa using hnz)
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      set accC := mCore ++ accDp
      have hinvC : LpPreludeInv accC := hinvDp.append mCore
      have hlC : accC.length = b2 + 8 := by simp [accC, mCore, hlDp_eq, b2]
      set b3 := b2 + 8
      have goMC : ∀ mm idx, idx < b → idxGetG (mm ++ accC) idx = idxGetG accM idx := fun mm idx h =>
        by
        rw [show mm ++ accC = (mm ++ mCore) ++ accDp by simp [accC, List.append_assoc]]; exact goM _
          idx h
      obtain ⟨t0, h_t0⟩ := opaque_fn (fun x => x i2 * x i2 - x i3 * x i3)
      obtain ⟨t1, h_t1⟩ := opaque_fn (fun x => X4 x * X4 x)
      obtain ⟨t2, h_t2⟩ := opaque_fn (fun x => t0 x * t0 x)
      obtain ⟨t3, h_t3⟩ := opaque_fn (fun x => t1 x - t2 x)
      obtain ⟨t4, h_t4⟩ := opaque_fn (fun x => Real.sqrt (fDel x))
      obtain ⟨t5, h_t5⟩ := opaque_fn (fun x => x i2 * x i3)
      obtain ⟨t6, h_t6⟩ := opaque_fn (fun x => (x i4)⁻¹)
      obtain ⟨t7, h_t7⟩ := opaque_fn (fun x => t3 x * t6 x)
      obtain ⟨t8, h_t8⟩ := opaque_fn (fun x => t5 x * t7 x)
      obtain ⟨t9, h_t9⟩ := opaque_fn (fun x => t8 x * t4 x)
      set mCT := [t9, t8, t7, t6, t5, t4, t3, t2, t1, t0]
      have hfCT := fold_uy2_correction_block
        i2 i3 i4 b b3 s0 s1 s2 s3 accC accM hlC h24 hinvC hinv.toLpPreludeInv goMC fDel X4 rfl
        (fun m => by
          rw [show m ++ accC = (m ++ mCore) ++ accDp by simp [accC, List.append_assoc]]
          exact hgDel _) t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
        h_t0 h_t1 h_t2 h_t3 h_t4 h_t5 h_t6 h_t7 h_t8 h_t9
      set accCT := mCT ++ accC
      have hinvCT : LpPreludeInv accCT := hinvC.append mCT
      have hlCT : accCT.length = b3 + 10 := by simp [accCT, mCT, hlC, b3]
      have hgt9 : idxGetG accCT (b3 + 9) = some t9 := by
        rw [show b3 + 9 = b3 + [t8, t7, t6, t5, t4, t3, t2, t1, t0].length from rfl]; exact lp_hd
          accC hlC t9 _
      set twoCLin : OxI.QR := if (cLin.d + 1) % 2 == 0 then ⟨cLin.n, (cLin.d + 1) / 2 - 1⟩ else ⟨2 *
        cLin.n, cLin.d⟩
      obtain ⟨fSc, mSc, hfSc, hlSc, hgSc, hfSc_eq⟩ := fold_scaleBlock twoCLin (b3 + 9) accCT t9
        hinvCT hgt9 (by omega)
      rw [hlCT] at hfSc hgSc
      set accSc := mSc ++ accCT
      have hgc7 : idxGetG accSc (b2 + 7) = some c7 := by
        rw [show accSc = (mSc ++ mCT) ++ accC by simp [accSc, accCT, List.append_assoc],
            idxGetG_append _ accC _ (by omega), show b2 + 7 = b2 + [c6, c5, c4, c3, c2, c1,
              c0].length from rfl]
        exact lp_hd accDp hlDp_eq c7 _
      set fOut : (Fin 6 → ℝ) → ℝ := fun x => c7 x + fSc x
      have hfOut : FoldI evalLpFunI [mk2 2 (b2+7) (scaleIdx twoCLin (b3+9) (b3+10))] accSc = some
        (fOut :: accSc) := by
        refine fold_cons_eq ?_ rfl
        simp only [evalLpFunI, evalLpFun, mk2]; rw [hgc7, hgSc]
      refine ⟨fOut, accSc, ?_, fun x => ?_⟩
      · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        (fold_append_chain hfDel hfDp) hfCore) hfCT) hfSc) hfOut
        simp only [List.append_assoc] at hall ⊢; exact hall
      · simp only [uy2Core, hcne, ↓reduceIte, fOut, hfSc_eq x, twoCLin, qrToQ_twoCLin cLin,
          h_c7, h_c6, h_c5, h_c4, h_c3, h_c2, h_c1, h_c0, h_t9, h_t8, h_t7, h_t6, h_t5, h_t4, h_t3,
            h_t2, h_t1, h_t0,
          hfDel_clean x, fDp, fM, fMp, X4]
  fin_cases slot
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 0 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 0 1 2 3 4 5 (fun x => by unfold sumX; ring) (mMpBlock 0 ⟨0,
      0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [uy2Target] using hff x⟩
    have hall := fold_append_chain hfM hfT
    unfold mkUy2Nodes cycPerm; dsimp only; by_cases hz : (cLin.n == 0) = true <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 1 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 1 2 0 4 5 3 (fun x => by unfold sumX; ring) (mMpBlock 1 ⟨0,
      0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [uy2Target] using hff x⟩
    have hall := fold_append_chain hfM hfT
    unfold mkUy2Nodes cycPerm; dsimp only; by_cases hz : (cLin.n == 0) = true <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 2 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 2 0 1 5 3 4 (fun x => by unfold sumX; ring) (mMpBlock 2 ⟨0,
      0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [uy2Target] using hff x⟩
    have hall := fold_append_chain hfM hfT
    unfold mkUy2Nodes cycPerm; dsimp only; by_cases hz : (cLin.n == 0) = true <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall

theorem uy2_pos_of_treeL2Plus (slot : Fin 3) (cLin : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkUy2Adapter slot cLin] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  refine checkLpTreeL2Plus_single_sound (mkUy2Adapter slot cLin) _ guard root ?_ ?_ symPairs tree
    hchk
  · have hvoc : ∀ s0 s1 s2 s3 nd, nd ∈ mkUy2Nodes slot cLin s0 s1 s2 s3 → nd.op ≤ 7 ∨ nd.op = 11 :=
    by
      intro s0 s1 s2 s3 nd h; unfold mkUy2Nodes at h; dsimp only at h
      by_cases hz : (cLin.n == 0) = true
      · simp only [hz, ↓reduceIte, List.mem_append] at h
        rcases h with ((((h | h) | h) | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
        rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
        · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        · exact vocab_scaleBlock _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    intro _ sqrts nd h; unfold mkUy2Adapter at h
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [] => exact hvoc ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ nd h
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
      match sqrts with
      | [s0, s1, s2, s3] => exact hvoc s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkUy2Adapter at hne ⊢
    by_cases hz : (cLin.n == 0) = true
    · have hne0 : (cLin.n != 0) = false := by simp [bne, hz]
      simp only [hz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · have hnz : (cLin.n == 0) = false := Bool.eq_false_iff.mpr hz
      have hne0 : (cLin.n != 0) = true := by simp [bne, hnz]
      simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin s0 s1 s2 s3
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

/-! ### L2+ DAG 6: `mkCleanDerivLinNodes` (`±(y4*M + cLin*y2*y3*u*sqrt(Delta))`) -/

/-- Polynomial part of the derivative after substituting the linear comparison bound. -/
noncomputable def cleanDerivLinCore (cLin e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let M := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
  if cLin = 0 then M
  else
    let u := upsX (y2 * y2) (y3 * y3) (y4 * y4)
    y4 * M + cLin * ((y2 * y3 * u) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-- Signed derivative target after eliminating the selected dihedral term. -/
noncomputable def cleanDerivLinTarget (slot : Fin 3) (negate : Bool) (cLin aDih : ℝ) (x : Fin 6 → ℝ)
  : ℝ :=
  let raw := match slot.val with
    | 0 => cleanDerivLinCore cLin (rho (x 0) + aDih) (rho (x 1)) (rho (x 2)) (x 0) (x 1) (x 2) (x 3)
      (x 4) (x 5)
    | 1 => cleanDerivLinCore cLin (rho (x 1)) (rho (x 2)) (rho (x 0) + aDih) (x 1) (x 2) (x 0) (x 4)
      (x 5) (x 3)
    | _ => cleanDerivLinCore cLin (rho (x 2)) (rho (x 0) + aDih) (rho (x 1)) (x 2) (x 0) (x 1) (x 5)
      (x 3) (x 4)
  if negate then -raw else raw

theorem fold_mkCleanDerivLinNodes (slot : Fin 3) (negate : Bool) (cLin aDih s0 s1 s2 s3 : OxI.QR)
    (hcne : cLin.n ≠ 0) :
    ∃ ff fs, FoldI evalLpFunI (mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3) [] = some (ff
      :: fs) ∧
      (∀ x, ff x = cleanDerivLinTarget slot negate (qrToQ cLin : ℝ) (qrToQ aDih : ℝ) x) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hcRne : (qrToQ cLin : ℝ) ≠ 0 := by
    rw [qrToQ_eq_real]; apply div_ne_zero (by exact_mod_cast hcne) (by positivity)
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6) (e1 e2 e3 : (Fin 6 → ℝ) → ℝ)
      (m : MMpLayout) (accM : List ((Fin 6 → ℝ) → ℝ)),
      MMpInv i1 i2 i3 i4 i5 i6 e1 e2 e3 m accM →
      m.a1 < m.nextBase → m.a2 < m.nextBase → m.a3 < m.nextBase → m.u < m.nextBase → m.idxM <
        m.nextBase →
      let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
      let b := m.nextBase
      let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b
      let b1 := b + 15
      let bMid : List (OxI.NNode 6) := [
        mks (b+14) s0 s1 s2 s3, mk2 4 i4.val m.idxM, mk2 4 i2.val i3.val,
        mk2 4 (b1+2) m.u, mk2 4 (b1+3) b1]
      let b2 := b1 + 5
      let bSc := scaleBlock cLin (b1+4) b2
      let resIdx := b2 + bSc.length
      let tail := bDel ++ bMid ++ bSc ++ [mk2 2 (b1+1) (scaleIdx cLin (b1+4) b2)] ++
        (if negate then [mk2 3 12 resIdx] else [])
      ∃ ff fs, FoldI evalLpFunI tail accM = some (ff :: fs) ∧
        (∀ x, ff x =
          let raw := cleanDerivLinCore (qrToQ cLin : ℝ) (e1 x) (e2 x) (e3 x)
            (x i1) (x i2) (x i3) (x i4) (x i5) (x i6)
          if negate then -raw else raw) := by
    intro i1 i2 i3 i4 i5 i6 e1 e2 e3 m accM hinv ha1l ha2l ha3l hul hMl
    set b := m.nextBase
    have hlM : accM.length = b := hinv.hlenM
    have h24 : 24 ≤ b := by rw [← hlM]; exact hinv.hlen
    set fM : (Fin 6 → ℝ) → ℝ := fun x => mPolyCore (e1 x) (e2 x) (e3 x) (x i1) (x i2) (x i3) (x i4)
      (x i5) (x i6)
    set fA1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4
    set fA2 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5
    set fA3 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6
    set fU : (Fin 6 → ℝ) → ℝ := fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - fA1 x * fA1 x
    have hu_eq : ∀ x, fU x = upsX (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) := fun x => by
      unfold upsX
      simp only [fU, fA1]
      ring
    obtain ⟨fDel, mDel, hfDel, hlDel, hfDel_eq⟩ := fold_deltaFromABlock (6+i1.val) (6+i2.val)
      (6+i3.val) m.a1 m.a2 m.a3 accM
      (fun x => x i1 * x i1) (fun x => x i2 * x i2) (fun x => x i3 * x i3) fA1 fA2 fA3
        hinv.toLpPreludeInv
      (hinv.hx i1) (by omega) (hinv.hx i2) (by omega) (hinv.hx i3) (by omega)
      hinv.ha1 (by omega) hinv.ha2 (by omega) hinv.ha3 (by omega)
    rw [hlM] at hfDel
    have hfDel_clean : ∀ x, fDel x = deltaY (x i1) (x i2) (x i3) (x i4) (x i5) (x i6) := by
      intro x; rw [hfDel_eq x]; unfold deltaY deltaX; simp only [fA1, fA2, fA3]; ring
    set accD := (fDel :: mDel) ++ accM
    have hinvD : LpPreludeInv accD := hinv.toLpPreludeInv.append _
    have hlD : accD.length = b + 15 := by simp [accD, hlDel, hlM]; omega
    set b1 := b + 15
    have goMD : ∀ mm idx, idx < b → idxGetG (mm ++ accD) idx = idxGetG accM idx := fun mm idx h =>
      by
      rw [show mm ++ accD = (mm ++ (fDel :: mDel)) ++ accM by simp [accD, List.append_assoc],
        idxGetG_append _ accM idx (by omega)]
    have hgDel : idxGetG accD (b + 14) = some fDel := by
      rw [show b + 14 = accM.length + mDel.length from by simp [hlM, hlDel]]; exact get_head_lp fDel
        mDel accM
    set k0 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fDel x)
    set k1 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * fM x
    set k2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i3
    set k3 : (Fin 6 → ℝ) → ℝ := fun x => k2 x * fU x
    set k4 : (Fin 6 → ℝ) → ℝ := fun x => k3 x * k0 x
    set mMid := [k4, k3, k2, k1, k0]
    have hfMid : FoldI evalLpFunI
        [mks (b+14) s0 s1 s2 s3, mk2 4 i4.val m.idxM, mk2 4 i2.val i3.val, mk2 4 (b1+2) m.u, mk2 4
          (b1+3) b1] accD =
        some (mMid ++ accD) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
        ?_ rfl))))
      · simp only [evalLpFunI, evalLpFun, mks]; rw [hgDel]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ i4.val (by omega), hinv.hy i4, goMD _
        m.idxM hMl, hinv.hM]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goMD _ i2.val (by omega), hinv.hy i2, goMD _
        i3.val (by omega), hinv.hy i3]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b1+2 = accD.length + [k1, k0].length from
        by simp [hlD, b1], get_head_lp k2 _ accD, goMD _ m.u hul, hinv.hu]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b1+3 = accD.length + [k2, k1, k0].length
        from by simp [hlD, b1], get_head_lp k3 _ accD, show b1 = accD.length + [].length from by
        simp [hlD, b1], get_in_m_lp [k3, k2, k1] [] accD k0]
    set accMid := mMid ++ accD
    have hinvMid : LpPreludeInv accMid := hinvD.append mMid
    have hlMid : accMid.length = b1 + 5 := by simp [accMid, mMid, hlD, b1]
    have hgk4 : idxGetG accMid (b1 + 4) = some k4 := by
      rw [show b1+4 = accD.length + [k3, k2, k1,
      k0].length from by simp [hlD, b1]]
      exact get_head_lp k4 _ accD
    have hgk1 : idxGetG accMid (b1 + 1) = some k1 := by
      rw [show b1+1 = accD.length + [k0].length
      from by simp [hlD, b1]]
      exact get_in_m_lp [k4, k3, k2] [k0] accD k1
    obtain ⟨fSc, mSc, hfSc, hlSc, hgSc, hfSc_eq⟩ := fold_scaleBlock cLin (b1 + 4) accMid k4 hinvMid
      hgk4 (by omega)
    rw [hlMid] at hfSc hgSc
    set accSc := mSc ++ accMid
    have hlSc_eq : accSc.length = b1 + 5 + (scaleBlock cLin (b1 + 4) (b1 + 5)).length := by
      simp [accSc, hlSc, hlMid]
      omega
    have hgk1Sc : idxGetG accSc (b1 + 1) = some k1 := by rw [idxGetG_append mSc accMid (b1 + 1) (by
      omega), hgk1]
    set fAdd : (Fin 6 → ℝ) → ℝ := fun x => k1 x + fSc x
    have hfAdd : FoldI evalLpFunI [mk2 2 (b1+1) (scaleIdx cLin (b1+4) (b1+5))] accSc = some (fAdd ::
      accSc) := by
      refine fold_cons_eq ?_ rfl; simp only [evalLpFunI, evalLpFun, mk2]; rw [hgk1Sc, hgSc]
    have hfAdd_eq : ∀ x, fAdd x = cleanDerivLinCore (qrToQ cLin : ℝ) (e1 x) (e2 x) (e3 x) (x i1) (x
      i2) (x i3) (x i4) (x i5) (x i6) := by
      intro x; simp only [cleanDerivLinCore, hcRne, ↓reduceIte, fAdd, k1, hfSc_eq x, k4, k3, k2, k0,
        hfDel_clean x, hu_eq x, fM]
    cases negate
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨fAdd, accSc, ?_, hfAdd_eq⟩
      have hall := fold_append_chain (fold_append_chain (fold_append_chain hfDel hfMid) hfSc) hfAdd
      simp only [List.append_assoc] at hall ⊢; exact hall
    · simp only [↓reduceIte]
      set fNeg : (Fin 6 → ℝ) → ℝ := fun x => 0 - fAdd x
      have hinvAdd : LpPreludeInv (fAdd :: accSc) := (hinvMid.append mSc).append [fAdd]
      have hfNeg : FoldI evalLpFunI [mk2 3 12 (b1 + 5 + (scaleBlock cLin (b1 + 4) (b1 + 5)).length)]
        (fAdd :: accSc) =
          some (fNeg :: fAdd :: accSc) := by
        refine fold_cons_eq ?_ rfl; simp only [evalLpFunI, evalLpFun, mk2]
        rw [hinvAdd.hc0, ← hlSc_eq, idxGetG_cons_top fAdd accSc]
      refine ⟨fNeg, fAdd :: accSc, ?_, fun x => by simp [fNeg, hfAdd_eq x]⟩
      have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfDel
        hfMid) hfSc) hfAdd) hfNeg
      simp only [List.append_assoc] at hall ⊢; exact hall
  have hnb : ∀ (s : Fin 3), (mMpBlock s aDih).a1 < (mMpBlock s aDih).nextBase ∧
      (mMpBlock s aDih).a2 < (mMpBlock s aDih).nextBase ∧ (mMpBlock s aDih).a3 < (mMpBlock s
        aDih).nextBase ∧
      (mMpBlock s aDih).u < (mMpBlock s aDih).nextBase ∧ (mMpBlock s aDih).idxM < (mMpBlock s
        aDih).nextBase := by
    intro s; unfold mMpBlock; dsimp only; split_ifs <;> omega
  fin_cases slot
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 0 aDih
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnb 0
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 0 1 2 3 4 5 _ _ _ (mMpBlock 0 aDih) accM hinvM h1 h2 h3 h4 h5
    refine ⟨ff, fs, ?_, fun x => by simpa [cleanDerivLinTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT; unfold mkCleanDerivLinNodes cycPerm; dsimp only
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 1 aDih
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnb 1
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 1 2 0 4 5 3 _ _ _ (mMpBlock 1 aDih) accM hinvM h1 h2 h3 h4 h5
    refine ⟨ff, fs, ?_, fun x => by simpa [cleanDerivLinTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT; unfold mkCleanDerivLinNodes cycPerm; dsimp only
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 2 aDih
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnb 2
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 2 0 1 5 3 4 _ _ _ (mMpBlock 2 aDih) accM hinvM h1 h2 h3 h4 h5
    refine ⟨ff, fs, ?_, fun x => by simpa [cleanDerivLinTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT; unfold mkCleanDerivLinNodes cycPerm; dsimp only
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall

theorem cleanDerivLin_pos_of_treeL2Plus (slot : Fin 3) (negate : Bool) (cLin aDih : OxI.QR)
    (hcne : cLin.n ≠ 0)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkCleanDerivLinAdapter slot negate cLin aDih] guard symPairs root
      tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cleanDerivLinTarget slot negate (qrToQ cLin : ℝ) (qrToQ aDih : ℝ) x := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine checkLpTreeL2Plus_single_sound (mkCleanDerivLinAdapter slot negate cLin aDih) _ guard root
    ?_ ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkCleanDerivLinAdapter at h
    match sqrts with
    | [] => simp [hnz] at h
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte] at h
      unfold mkCleanDerivLinNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot aDih nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · cases negate
        · simp at h
        · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkCleanDerivLinAdapter at hne ⊢
    match sqrts with
    | [] => simp [hnz] at hne
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte]
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 hcne
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

/-! ### L2+ DAG 7: `mkPureConcNodes` (`M*(x4*(2*up/u + Dp/D) - 1) - 2*x4*Mp`) -/

/-- Polynomial concavity target with the specified cyclic edge ordering. -/
noncomputable def pureConcTarget (slot : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => pureConcCore (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  | 1 => pureConcCore (x 1) (x 2) (x 0) (x 4) (x 5) (x 3)
  | _ => pureConcCore (x 2) (x 0) (x 1) (x 5) (x 3) (x 4)

theorem fold_mkPureConcNodes (slot : Fin 3) :
    ∃ ff fs, FoldI evalLpFunI (mkPureConcNodes slot) [] = some (ff :: fs) ∧
      (∀ x, ff x = pureConcTarget slot x) := by
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6)
      (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
        + x i6 * x i6 = sumX x)
      (m : MMpLayout) (accM : List ((Fin 6 → ℝ) → ℝ)),
      MMpInv i1 i2 i3 i4 i5 i6 (fun x => rho (x i1)) (fun x => rho (x i2)) (fun x => rho (x i3)) m
        accM →
      m.a1 < m.nextBase → m.a2 < m.nextBase → m.a3 < m.nextBase → m.idxS < m.nextBase →
      m.u < m.nextBase → m.up < m.nextBase → m.idxM < m.nextBase → m.idxMp < m.nextBase →
      let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
      let x4 := 6 + i4.val; let x5 := 6 + i5.val; let x6 := 6 + i6.val
      let b := m.nextBase
      let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b
      let b1 := b + 15
      let bDp := d4Block x1 x2 x3 x4 x5 x6 m.idxS b1
      let b2 := b1 + 9
      let bTail : List (OxI.NNode 6) := [
        mk2 4 14 m.up, mk2 5 m.u 0, mk2 4 b2 (b2+1), mk2 5 (b+14) 0, mk2 4 (b1+8) (b2+3),
        mk2 2 (b2+2) (b2+4), mk2 4 x4 (b2+5), mk2 3 (b2+6) 13, mk2 4 m.idxM (b2+7),
        mk2 4 14 x4, mk2 4 (b2+9) m.idxMp, mk2 3 (b2+8) (b2+10)]
      ∃ ff fs, FoldI evalLpFunI (bDel ++ bDp ++ bTail) accM = some (ff :: fs) ∧
        (∀ x, ff x = pureConcCore (x i1) (x i2) (x i3) (x i4) (x i5) (x i6)) := by
    intro i1 i2 i3 i4 i5 i6 hpermS m accM hinv ha1l ha2l ha3l hSl hul hupl hMl hMpl
    set b := m.nextBase
    have hlM : accM.length = b := hinv.hlenM
    have h24 : 24 ≤ b := by rw [← hlM]; exact hinv.hlen
    set fA1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4
    set fA2 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5
    set fA3 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6
    set fU : (Fin 6 → ℝ) → ℝ := fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - fA1 x * fA1 x
    set fUp : (Fin 6 → ℝ) → ℝ := fun x => 2 * fA1 x
    set fM : (Fin 6 → ℝ) → ℝ := fun x => mPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1) (x
      i2) (x i3) (x i4) (x i5) (x i6)
    set fMp : (Fin 6 → ℝ) → ℝ := fun x => mpPolyCore (rho (x i1)) (rho (x i2)) (rho (x i3)) (x i1)
      (x i2) (x i3) (x i4) (x i5) (x i6)
    obtain ⟨fDel, mDel, hfDel, hlDel, hfDel_eq⟩ := fold_deltaFromABlock (6+i1.val) (6+i2.val)
      (6+i3.val) m.a1 m.a2 m.a3 accM
      (fun x => x i1 * x i1) (fun x => x i2 * x i2) (fun x => x i3 * x i3) fA1 fA2 fA3
        hinv.toLpPreludeInv
      (hinv.hx i1) (by omega) (hinv.hx i2) (by omega) (hinv.hx i3) (by omega)
      hinv.ha1 (by omega) hinv.ha2 (by omega) hinv.ha3 (by omega)
    rw [hlM] at hfDel
    have hfDel_clean : ∀ x, fDel x = deltaY (x i1) (x i2) (x i3) (x i4) (x i5) (x i6) := by
      intro x; rw [hfDel_eq x]; unfold deltaY deltaX; simp only [fA1, fA2, fA3]; ring
    set accD := (fDel :: mDel) ++ accM
    have hinvD : LpPreludeInv accD := hinv.toLpPreludeInv.append _
    have hlD : accD.length = b + 15 := by simp [accD, hlDel, hlM]; omega
    obtain ⟨mDp, hfDp, hlDp⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 m.idxS accD hinvD
      (by rw [idxGetG_append _ accM m.idxS (by omega), hinv.hS]) (by omega) hpermS
    rw [hlD] at hfDp
    set fDp : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 *
      x i4) (x i5 * x i5) (x i6 * x i6)
    set accDp := (fDp :: mDp) ++ accD
    have hlDp_eq : accDp.length = b + 15 + 9 := by simp [accDp, hlDp, hlD]; omega
    set b2 := b + 15 + 9
    have goM : ∀ mm idx, idx < b → idxGetG (mm ++ accDp) idx = idxGetG accM idx := fun mm idx h =>
      by
      have hm : mm ++ accDp = (mm ++ (fDp :: mDp) ++ (fDel :: mDel)) ++ accM := by simp [accDp,
        accD, List.append_assoc]
      rw [hm, idxGetG_append _ accM idx (by omega)]
    have hgDel : ∀ mm, idxGetG (mm ++ accDp) (b + 14) = some fDel := fun mm => by
      rw [show mm ++ accDp = (mm ++ (fDp :: mDp)) ++ accD by simp [accDp, List.append_assoc],
          idxGetG_append _ accD _ (by omega), show b + 14 = accM.length + mDel.length from by simp
            [hlM, hlDel]]
      exact get_head_lp fDel mDel accM
    have hgDp : ∀ mm, idxGetG (mm ++ accDp) (b + 15 + 8) = some fDp := fun mm => by
      rw [idxGetG_append mm accDp _ (by omega), show b + 15 + 8 = accD.length + mDp.length from by
        simp [hlD, hlDp]]
      exact get_head_lp fDp mDp accD
    set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
    let p0 : (Fin 6 → ℝ) → ℝ := fun x => 2 * fUp x
    have h_p0 : p0 = fun x => 2 * fUp x := rfl
    let p1 : (Fin 6 → ℝ) → ℝ := fun x => (fU x)⁻¹
    have h_p1 : p1 = fun x => (fU x)⁻¹ := rfl
    let p2 : (Fin 6 → ℝ) → ℝ := fun x => p0 x * p1 x
    have h_p2 : p2 = fun x => p0 x * p1 x := rfl
    let p3 : (Fin 6 → ℝ) → ℝ := fun x => (fDel x)⁻¹
    have h_p3 : p3 = fun x => (fDel x)⁻¹ := rfl
    let p4 : (Fin 6 → ℝ) → ℝ := fun x => fDp x * p3 x
    have h_p4 : p4 = fun x => fDp x * p3 x := rfl
    let p5 : (Fin 6 → ℝ) → ℝ := fun x => p2 x + p4 x
    have h_p5 : p5 = fun x => p2 x + p4 x := rfl
    let p6 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * p5 x
    have h_p6 : p6 = fun x => X4 x * p5 x := rfl
    let p7 : (Fin 6 → ℝ) → ℝ := fun x => p6 x - 1
    have h_p7 : p7 = fun x => p6 x - 1 := rfl
    let p8 : (Fin 6 → ℝ) → ℝ := fun x => fM x * p7 x
    have h_p8 : p8 = fun x => fM x * p7 x := rfl
    let p9 : (Fin 6 → ℝ) → ℝ := fun x => 2 * X4 x
    have h_p9 : p9 = fun x => 2 * X4 x := rfl
    let p10 : (Fin 6 → ℝ) → ℝ := fun x => p9 x * fMp x
    have h_p10 : p10 = fun x => p9 x * fMp x := rfl
    let p11 : (Fin 6 → ℝ) → ℝ := fun x => p8 x - p10 x
    have h_p11 : p11 = fun x => p8 x - p10 x := rfl
    have hfT : FoldI evalLpFunI
        [mk2 4 14 m.up, mk2 5 m.u 0, mk2 4 b2 (b2+1), mk2 5 (b+14) 0, mk2 4 (b+15+8) (b2+3),
         mk2 2 (b2+2) (b2+4), mk2 4 (6+i4.val) (b2+5), mk2 3 (b2+6) 13, mk2 4 m.idxM (b2+7),
         mk2 4 14 (6+i4.val), mk2 4 (b2+9) m.idxMp, mk2 3 (b2+8) (b2+10)] accDp =
        some (p11 :: [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ accDp) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
        ?_
        (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
        (fold_cons_app ?_ (fold_cons_app ?_ rfl)))))))))))
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show accDp = [] ++ accDp from rfl, goM [] 14 (by
        omega), hinv.hc2, goM [] m.up hupl, hinv.hup, h_p0]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ m.u hul, hinv.hu, h_p1]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+1 = b2 + [p0].length from rfl, lp_hd
        accDp hlDp_eq p1 _, show b2 = b2 + [].length from rfl, lp_st accDp hlDp_eq p0 [p1] [], h_p2]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgDel _, h_p3]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgDp _, show b2+3 = b2 + [p2, p1, p0].length
        from rfl, lp_hd accDp hlDp_eq p3 _, h_p4]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+2 = b2 + [p1, p0].length from rfl, lp_st
        accDp hlDp_eq p2 [p4, p3] _, show b2+4 = b2 + [p3, p2, p1, p0].length from rfl, lp_hd accDp
        hlDp_eq p4 _, h_p5]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ (6+i4.val) (by omega), hinv.hx i4, show
        b2+5 = b2 + [p4, p3, p2, p1, p0].length from rfl, lp_hd accDp hlDp_eq p5 _, h_p6]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+6 = b2 + [p5, p4, p3, p2, p1, p0].length
        from rfl, lp_hd accDp hlDp_eq p6 _, goM _ 13 (by omega), hinv.hc1, h_p7]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ m.idxM hMl, hinv.hM, show b2+7 = b2 + [p6,
        p5, p4, p3, p2, p1, p0].length from rfl, lp_hd accDp hlDp_eq p7 _, h_p8]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goM _ 14 (by omega), hinv.hc2, goM _ (6+i4.val)
        (by omega), hinv.hx i4, h_p9]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+9 = b2 + [p8, p7, p6, p5, p4, p3, p2,
        p1, p0].length from rfl, lp_hd accDp hlDp_eq p9 _, goM _ m.idxMp hMpl, hinv.hMp, h_p10]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b2+8 = b2 + [p7, p6, p5, p4, p3, p2, p1,
        p0].length from rfl, lp_st accDp hlDp_eq p8 [p10, p9] _, show b2+10 = b2 + [p9, p8, p7, p6,
        p5, p4, p3, p2, p1, p0].length from rfl, lp_hd accDp hlDp_eq p10 _, h_p11]
    refine ⟨p11, [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ accDp, ?_, fun x => ?_⟩
    · have hall := fold_append_chain (fold_append_chain hfDel hfDp) hfT
      simp only [List.append_assoc] at hall ⊢; exact hall
    · simp only [pureConcCore, h_p11, h_p10, h_p9, h_p8, h_p7, h_p6, h_p5, h_p4, h_p3, h_p2, h_p1,
      h_p0,
        hfDel_clean x, fDp, fM, fMp, fU, fUp, fA1, X4]
  fin_cases slot
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 0 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 0 1 2 3 4 5 (fun x => by unfold sumX; ring) (mMpBlock 0 ⟨0,
      0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [pureConcTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT; unfold mkPureConcNodes cycPerm; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 1 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 1 2 0 4 5 3 (fun x => by unfold sumX; ring) (mMpBlock 1 ⟨0,
      0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [pureConcTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT; unfold mkPureConcNodes cycPerm; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall
  · obtain ⟨accM, hfM, hinvM⟩ := fold_mMpBlock 2 ⟨0, 0⟩
    simp only [qrToQ_zero_pair, add_zero] at hinvM
    obtain ⟨ff, fs, hfT, hff⟩ := hstep 2 0 1 5 3 4 (fun x => by unfold sumX; ring) (mMpBlock 2 ⟨0,
      0⟩) accM hinvM
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)
    refine ⟨ff, fs, ?_, fun x => by simpa [pureConcTarget] using hff x⟩
    have hall := fold_append_chain hfM hfT; unfold mkPureConcNodes cycPerm; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall

theorem pureConc_pos_of_treeL2Plus (slot : Fin 3)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkPureConcAdapter slot] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < pureConcTarget slot x := by
  refine checkLpTreeL2Plus_single_sound (mkPureConcAdapter slot) _ guard root ?_ ?_ symPairs tree
    hchk
  · intro _ _ nd h; unfold mkPureConcAdapter mkPureConcNodes at h; dsimp only at h
    simp only [List.mem_append] at h
    rcases h with ((((h | h) | h) | h) | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
    · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkPureConcNodes slot
    exact ⟨ff, fs, hf, fun x _ => hff x⟩


end Kepler.Nli.Engines.LpCompact
