/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks

/-!
# LpCompact L2+ Simplex Concavity DAG Bridge (`7761782916`)

Modular sub-module of `BridgesL2Plus`: `mkSimplexConcNodes` (0-`atan`, 0-`sqrt`).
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

private theorem hx_at {acc : List ((Fin 6 → ℝ) → ℝ)} (hinv : LpPreludeInv acc)
    (j : Fin 6) (k : Nat) (hk : k = 6 + j.val := by rfl) :
    idxGetG acc k = some (fun x => x j * x j) := by
  subst hk; exact hinv.hx j

private theorem hy_at {acc : List ((Fin 6 → ℝ) → ℝ)} (hinv : LpPreludeInv acc)
    (j : Fin 6) (k : Nat) (hk : k = j.val := by rfl) :
    idxGetG acc k = some (fun x => x j) := by
  subst hk; exact hinv.hy j

/-! ### L2+ DAG 8: `mkSimplexConcNodes` (`7761782916` 0-`atan`, 0-`sqrt` simplex concavity) -/

/-- Polynomial concavity target after imposing the simplex constraint on the fourth length. -/
noncomputable def simplexConcTarget (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2
  let y4 := 25 / 4 - x 4 - x 5; let y5 := x 4; let y6 := x 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let a1 := x2 + x3 - x4
  let D := deltaY y1 y2 y3 y4 y5 y6
  let d42 := deltaX4 x2 x3 x1 x5 x6 x4
  let u4 := 4 * (x2 * x3) - a1 * a1
  let u5 := 4 * (x3 * x1) - (x1 + x3 - x5) * (x1 + x3 - x5)
  let M4 := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
  let dM4_dx5 := (2 * (x2 * y3)) * (2 * (rho y3 * (y2 * y3)) - rho y2 * a1)
  let t44_num := pureConcCore y1 y2 y3 y4 y5 y6
  let t45_num := (4 * (y4 * y5)) * (dM4_dx5 - (M4 * (d42 * D⁻¹)) * (1 / 2))
  let t55_num := pureConcCore y2 y3 y1 y5 y6 y4
  (t44_num + t45_num) * (y2 * u4)⁻¹ + t55_num * (y1 * u5)⁻¹

private structure SimplexPreInv (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop extends LpPreludeInv acc where
  hlen91 : acc.length = 91
  hy4 : idxGetG acc 26 = some (fun x => 25 / 4 - x 4 - x 5)
  hx4 : idxGetG acc 27 = some (fun x => (25 / 4 - x 4 - x 5) * (25 / 4 - x 4 - x 5))
  ha1 : idxGetG acc 29 = some (fun x => x 1 * x 1 + x 2 * x 2 - (25 / 4 - x 4 - x 5) * (25 / 4 - x 4
    - x 5))
  ha2 : idxGetG acc 31 = some (fun x => x 0 * x 0 + x 2 * x 2 - x 4 * x 4)
  ha3 : idxGetG acc 33 = some (fun x => x 0 * x 0 + x 1 * x 1 - x 5 * x 5)
  hD  : idxGetG acc 48 = some (fun x => deltaY (x 0) (x 1) (x 2) (25 / 4 - x 4 - x 5) (x 4) (x 5))
  hInvD : idxGetG acc 49 = some (fun x => (deltaY (x 0) (x 1) (x 2) (25 / 4 - x 4 - x 5) (x 4) (x
    5))⁻¹)
  hd41 : idxGetG acc 63 = some (fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) ((25 / 4 - x 4
    - x 5) * (25 / 4 - x 4 - x 5)) (x 4 * x 4) (x 5 * x 5))
  hd42 : idxGetG acc 72 = some (fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x
    5 * x 5) ((25 / 4 - x 4 - x 5) * (25 / 4 - x 4 - x 5)))
  hd43 : idxGetG acc 81 = some (fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
    ((25 / 4 - x 4 - x 5) * (25 / 4 - x 4 - x 5)) (x 4 * x 4))
  he1 : idxGetG acc 84 = some (fun x => rho (x 0))
  he2 : idxGetG acc 87 = some (fun x => rho (x 1))
  he3 : idxGetG acc 90 = some (fun x => rho (x 2))

private theorem fold_simplex_init_block
    (acc0 : List ((Fin 6 → ℝ) → ℝ)) (bInit : List (OxI.NNode 6))
    (hl0 : acc0.length = 24) (hinv0 : LpPreludeInv acc0)
    (hInit : bInit =
      [mkc ⟨25, 3⟩, mk2 3 24 4, mk2 3 25 5, mk2 4 26 26, mk2 2 7 8, mk2 3 28 27,
       mk2 2 6 8, mk2 3 30 10, mk2 2 6 7, mk2 3 32 11]) :
    let y4s : (Fin 6 → ℝ) → ℝ := fun x => 25 / 4 - x 4 - x 5
    let x4s : (Fin 6 → ℝ) → ℝ := fun x => y4s x * y4s x
    let n24 : (Fin 6 → ℝ) → ℝ := fun _ => (25 / 4 : ℝ)
    let n25 : (Fin 6 → ℝ) → ℝ := fun x => 25 / 4 - x 4
    let n28 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1 + x 2 * x 2
    let n29 : (Fin 6 → ℝ) → ℝ := fun x => n28 x - x4s x
    let n30 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 2 * x 2
    let n31 : (Fin 6 → ℝ) → ℝ := fun x => n30 x - x 4 * x 4
    let n32 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
    let n33 : (Fin 6 → ℝ) → ℝ := fun x => n32 x - x 5 * x 5
    let mInit := [n33, n32, n31, n30, n29, n28, x4s, y4s, n25, n24]
    FoldI evalLpFunI bInit acc0 = some (mInit ++ acc0) := by
  subst bInit
  intro y4s x4s n24 n25 n28 n29 n30 n31 n32 n33 mInit
  have hq25 : (qrToQ ⟨25, 3⟩ : ℝ) = 25 / 4 := by norm_num [qrToQ_eq_real]
  have gx : ∀ m (j : Fin 6) (k : Nat), k = 6 + j.val → idxGetG (m ++ acc0) k = some (fun x => x j
    * x j) := fun m j k hk => by
    subst hk
    rw [idxGetG_append m acc0 (6 + j.val) (by omega)]
    exact hinv0.hx j
  have gy : ∀ m (j : Fin 6) (k : Nat), k = j.val → idxGetG (m ++ acc0) k = some (fun x => x j) :=
    fun m j k hk => by subst hk; rw [idxGetG_append m acc0 j.val (by omega)]; exact hinv0.hy j
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
      rfl)))))))))
  · simp only [evalLpFunI, evalLpFun, mkc, n24, hq25]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24:Nat) = 24 + [].length from rfl, lp_hd
    acc0 hl0 n24 [], gy _ 4 4 rfl]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (25:Nat) = 24 + [n24].length from rfl, lp_hd
    acc0 hl0 n25 _, gy _ 5 5 rfl]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (26:Nat) = 24 + [n25, n24].length from rfl,
    lp_hd acc0 hl0 y4s _]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ 1 7 rfl, gx _ 2 8 rfl]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (28:Nat) = 24 + [x4s, y4s, n25, n24].length
    from rfl, lp_hd acc0 hl0 n28 _, show (27:Nat) = 24 + [y4s, n25, n24].length from rfl, lp_st
    acc0 hl0 x4s [n28] _]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ 0 6 rfl, gx _ 2 8 rfl]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (30:Nat) = 24 + [n29, n28, x4s, y4s, n25,
    n24].length from rfl, lp_hd acc0 hl0 n30 _, gx _ 4 10 rfl]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ 0 6 rfl, gx _ 1 7 rfl]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (32:Nat) = 24 + [n31, n30, n29, n28, x4s,
    y4s, n25, n24].length from rfl, lp_hd acc0 hl0 n32 _, gx _ 5 11 rfl]

private theorem fold_simplex_prefix :
    let bInit : List (OxI.NNode 6) := [
      mkc ⟨25, 3⟩, mk2 3 24 4, mk2 3 25 5, mk2 4 26 26,
      mk2 2 7 8, mk2 3 28 27, mk2 2 6 8, mk2 3 30 10, mk2 2 6 7, mk2 3 32 11]
    let bDel := deltaFromABlock 6 7 8 29 31 33 34
    let bS : List (OxI.NNode 6) := [mk2 5 48 0, mk2 2 6 7, mk2 2 50 8, mk2 2 27 10, mk2 2 52 11, mk2
      2 51 53]
    let bd41 := d4Block 6 7 8 27 10 11 54 55
    let bd42 := d4Block 7 8 6 10 11 27 54 64
    let bd43 := d4Block 8 6 7 11 27 10 54 73
    let br1 := rhoBlock 0 82; let br2 := rhoBlock 1 85; let br3 := rhoBlock 2 88
    ∃ acc, FoldI evalLpFunI (lpPreludeNodes ++ bInit ++ bDel ++ bS ++ bd41 ++ bd42 ++ bd43 ++ br1 ++
      br2 ++ br3) [] = some acc ∧
      SimplexPreInv acc := by
  intro bInit bDel bS bd41 bd42 bd43 br1 br2 br3
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  set y4s : (Fin 6 → ℝ) → ℝ := fun x => 25 / 4 - x 4 - x 5
  set x4s : (Fin 6 → ℝ) → ℝ := fun x => y4s x * y4s x
  set n24 : (Fin 6 → ℝ) → ℝ := fun _ => (25 / 4 : ℝ)
  set n25 : (Fin 6 → ℝ) → ℝ := fun x => 25 / 4 - x 4
  set n28 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1 + x 2 * x 2
  set n29 : (Fin 6 → ℝ) → ℝ := fun x => n28 x - x4s x
  set n30 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 2 * x 2
  set n31 : (Fin 6 → ℝ) → ℝ := fun x => n30 x - x 4 * x 4
  set n32 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
  set n33 : (Fin 6 → ℝ) → ℝ := fun x => n32 x - x 5 * x 5
  set mInit := [n33, n32, n31, n30, n29, n28, x4s, y4s, n25, n24]
  have hfInit := fold_simplex_init_block acc0 bInit hl0 hinv0 rfl
  set accI := mInit ++ acc0
  have hinvI : LpPreludeInv accI := hinv0.append mInit
  have hlI : accI.length = 34 := by simp [accI, mInit, hl0]
  have hg26I : idxGetG accI 26 = some y4s :=
    lp_st acc0 hl0 y4s [n33, n32, n31, n30, n29, n28, x4s] [n25, n24]
  have hg27I : idxGetG accI 27 = some x4s :=
    lp_st acc0 hl0 x4s [n33, n32, n31, n30, n29, n28] [y4s, n25, n24]
  have hg29I : idxGetG accI 29 = some n29 :=
    lp_st acc0 hl0 n29 [n33, n32, n31, n30] [n28, x4s, y4s, n25, n24]
  have hg31I : idxGetG accI 31 = some n31 :=
    lp_st acc0 hl0 n31 [n33, n32] [n30, n29, n28, x4s, y4s, n25, n24]
  have hg33I : idxGetG accI 33 = some n33 :=
    lp_hd acc0 hl0 n33 [n32, n31, n30, n29, n28, x4s, y4s, n25, n24]
  obtain ⟨fDel, mDel, hfDel, hlDel, hfDel_eq⟩ := fold_deltaFromABlock 6 7 8 29 31 33 accI
    (fun x => x 0 * x 0) (fun x => x 1 * x 1) (fun x => x 2 * x 2) n29 n31 n33 hinvI
    (hinvI.hx 0) (by omega) (hinvI.hx 1) (by omega) (hinvI.hx 2) (by omega)
    hg29I (by omega) hg31I (by omega) hg33I (by omega)
  rw [hlI] at hfDel
  have hfDel_eq' : fDel = fun x => deltaY (x 0) (x 1) (x 2) (y4s x) (x 4) (x 5) := by
    funext x; rw [hfDel_eq x]; unfold deltaY deltaX; simp only [n29, n28, n31, n30, n33, n32, x4s];
      ring
  set accD := (fDel :: mDel) ++ accI
  have hinvD : LpPreludeInv accD := hinvI.append _
  have hlD : accD.length = 49 := by simp [accD, hlDel, hlI]
  have hg48D : idxGetG accD 48 = some fDel := by
    rw [show (48:Nat) = accI.length + mDel.length from
      by simp [hlI, hlDel]]
    exact get_head_lp fDel mDel accI
  have hg27D : idxGetG accD 27 = some x4s := by
    rw [idxGetG_append _ accI 27 (by omega), hg27I]
  set fInvD : (Fin 6 → ℝ) → ℝ := fun x => (fDel x)⁻¹
  set s0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
  set s1 : (Fin 6 → ℝ) → ℝ := fun x => s0 x + x 2 * x 2
  set s2 : (Fin 6 → ℝ) → ℝ := fun x => x4s x + x 4 * x 4
  set s3 : (Fin 6 → ℝ) → ℝ := fun x => s2 x + x 5 * x 5
  set fS : (Fin 6 → ℝ) → ℝ := fun x => s1 x + s3 x
  set mS := [fS, s3, s2, s1, s0, fInvD]
  have hfS : FoldI evalLpFunI bS accD = some (mS ++ accD) := by
    have gx : ∀ m (j : Fin 6) (k : Nat), k = 6 + j.val → idxGetG (m ++ accD) k = some (fun x => x j
      * x j) := fun m j k hk => by
      subst hk
      rw [idxGetG_append m accD (6 + j.val) (by omega)]
      exact hinvD.hx j
    refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
      ?_ (fold_cons_app ?_ rfl)))))
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [hg48D]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [gx _ 0 6 rfl, gx _ 1 7 rfl]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (50:Nat) = 49 + [fInvD].length from rfl,
      lp_hd accD hlD s0 _, gx _ 2 8 rfl]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append _ accD 27 (by omega), hg27D, gx _ 4
      10 rfl]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (52:Nat) = 49 + [s1, s0, fInvD].length from
      rfl, lp_hd accD hlD s2 _, gx _ 5 11 rfl]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (51:Nat) = 49 + [s0, fInvD].length from rfl,
      lp_st accD hlD s1 [s3, s2] _, show (53:Nat) = 49 + [s2, s1, s0, fInvD].length from rfl, lp_hd
      accD hlD s3 _]
  set accS := mS ++ accD
  have hinvS : LpPreludeInv accS := hinvD.append mS
  have hlS : accS.length = 55 := by simp [accS, mS, hlD]
  have hg27S : idxGetG accS 27 = some x4s := by
    rw [idxGetG_append mS accD 27 (by omega), hg27D]
  have hg54S : idxGetG accS 54 = some fS := by
    rw [show (54:Nat) = accD.length + [s3, s2, s1, s0,
      fInvD].length from by simp [hlD]]
    exact get_head_lp fS _ accD
  have hsumS : ∀ x, x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x4s x + x 4 * x 4 + x 5 * x 5 = fS x := fun
    x => by simp only [fS, s3, s2, s1, s0]; ring
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block_gen 6 7 8 27 10 11 54 accS
    (fun x => x 0 * x 0) (fun x => x 1 * x 1) (fun x => x 2 * x 2) x4s (fun x => x 4 * x 4) (fun x
      => x 5 * x 5) fS hinvS
    (hinvS.hx 0) (by omega) (hinvS.hx 1) (by omega) (hinvS.hx 2) (by omega) hg27S (by omega)
      (hinvS.hx 4) (by omega) (hinvS.hx 5) (by omega) hg54S (by omega) hsumS
  rw [hlS] at hfd41
  set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x4s x) (x 4 *
    x 4) (x 5 * x 5)
  set acc41 := (fd41 :: md41) ++ accS
  have hinv41 : LpPreludeInv acc41 := hinvS.append _
  have hl41 : acc41.length = 64 := by simp [acc41, hld41, hlS]
  have hg27_41 : idxGetG acc41 27 = some x4s := by
    rw [idxGetG_append _ accS 27 (by omega), hg27S]
  have hg54_41 : idxGetG acc41 54 = some fS := by
    rw [idxGetG_append _ accS 54 (by omega), hg54S]
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block_gen 7 8 6 10 11 27 54 acc41
    (fun x => x 1 * x 1) (fun x => x 2 * x 2) (fun x => x 0 * x 0) (fun x => x 4 * x 4) (fun x => x
      5 * x 5) x4s fS hinv41
    (hinv41.hx 1) (by omega) (hinv41.hx 2) (by omega) (hinv41.hx 0) (by omega) (hinv41.hx 4) (by
      omega) (hinv41.hx 5) (by omega) hg27_41 (by omega) hg54_41 (by omega)
    (fun x => by rw [← hsumS x]; ring)
  rw [hl41] at hfd42
  set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x
    5 * x 5) (x4s x)
  set acc42 := (fd42 :: md42) ++ acc41
  have hinv42 : LpPreludeInv acc42 := hinv41.append _
  have hl42 : acc42.length = 73 := by simp [acc42, hld42, hl41]
  have hg27_42 : idxGetG acc42 27 = some x4s := by
    rw [idxGetG_append _ acc41 27 (by omega),
      hg27_41]
  have hg54_42 : idxGetG acc42 54 = some fS := by
    rw [idxGetG_append _ acc41 54 (by omega), hg54_41]
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block_gen 8 6 7 11 27 10 54 acc42
    (fun x => x 2 * x 2) (fun x => x 0 * x 0) (fun x => x 1 * x 1) (fun x => x 5 * x 5) x4s (fun x
      => x 4 * x 4) fS hinv42
    (hinv42.hx 2) (by omega) (hinv42.hx 0) (by omega) (hinv42.hx 1) (by omega) (hinv42.hx 5) (by
      omega) hg27_42 (by omega) (hinv42.hx 4) (by omega) hg54_42 (by omega)
    (fun x => by rw [← hsumS x]; ring)
  rw [hl42] at hfd43
  set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
    (x4s x) (x 4 * x 4)
  set acc43 := (fd43 :: md43) ++ acc42
  have hinv43 : LpPreludeInv acc43 := hinv42.append _
  have hl43 : acc43.length = 82 := by simp [acc43, hld43, hl42]
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock 0 acc43 hinv43; rw [hl43] at hfr1
  set accR1 := ((fun x => rho (x 0)) :: mr1) ++ acc43
  have hinvR1 : LpPreludeInv accR1 := hinv43.append _; have hlR1 : accR1.length = 85 := by simp
    [accR1, hlr1, hl43]
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock 1 accR1 hinvR1; rw [hlR1] at hfr2
  set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1
  have hinvR2 : LpPreludeInv accR2 := hinvR1.append _; have hlR2 : accR2.length = 88 := by simp
    [accR2, hlr2, hlR1]
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock 2 accR2 hinvR2; rw [hlR2] at hfr3
  set accR3 := ((fun x => rho (x 2)) :: mr3) ++ accR2
  have hinvR3 : LpPreludeInv accR3 := hinvR2.append _; have hlR3 : accR3.length = 91 := by simp
    [accR3, hlr3, hlR2]
  have hpI : ∀ idx, idx < 34 → idxGetG accR3 idx = idxGetG accI idx := fun idx hi => by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x =>
      rho (x 0)) :: mr1) ++
        (fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41) ++ mS ++ (fDel :: mDel)) ++ accI := by
      simp [accR3, accR2, accR1, acc43, acc42, acc41, accS, accD, List.append_assoc]
    rw [hm, idxGetG_append _ accI idx (by omega)]
  have hpS : ∀ idx, idx < 55 → idxGetG accR3 idx = idxGetG accS idx := fun idx hi => by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x =>
      rho (x 0)) :: mr1) ++
        (fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accS := by
      simp [accR3, accR2, accR1, acc43, acc42, acc41, List.append_assoc]
    rw [hm, idxGetG_append _ accS idx (by omega)]
  refine ⟨accR3, ?_, ⟨hinvR3, hlR3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain hf0 hfInit) hfDel) hfS) hfd41) hfd42) hfd43) hfr1) hfr2) hfr3
    simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hpI 26 (by omega), hg26I]
  · rw [hpI 27 (by omega), hg27I]
  · rw [hpI 29 (by omega), hg29I]
  · rw [hpI 31 (by omega), hg31I]
  · rw [hpI 33 (by omega), hg33I]
  · rw [hpS 48 (by omega), idxGetG_append mS accD 48 (by omega), hg48D, hfDel_eq']
  · have h49 : 49 = accD.length + ([] : List ((Fin 6 → ℝ) → ℝ)).length := by simp [hlD]
    rw [hpS 49 (by omega), h49]
    have hget := get_in_m_lp [fS, s3, s2, s1, s0] [] accD fInvD
    rw [show ([fS, s3, s2, s1, s0] ++ fInvD :: []) ++ accD = accS from rfl] at hget
    rw [hget]; congr 1; funext x; simp only [fInvD, hfDel_eq', y4s]
  · have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x =>
    rho (x 0)) :: mr1) ++
        (fd43 :: md43) ++ (fd42 :: md42)) ++ acc41 := by simp [accR3, accR2, accR1, acc43, acc42,
          List.append_assoc]
    rw [hm, idxGetG_append _ acc41 63 (by omega), show (63:Nat) = accS.length + md41.length from by
      simp [hlS, hld41]]
    exact get_head_lp fd41 md41 accS
  · have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x =>
    rho (x 0)) :: mr1) ++
        (fd43 :: md43)) ++ acc42 := by simp [accR3, accR2, accR1, acc43, List.append_assoc]
    rw [hm, idxGetG_append _ acc42 72 (by omega), show (72:Nat) = acc41.length + md42.length from by
      simp [hl41, hld42]]
    exact get_head_lp fd42 md42 acc41
  · have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x =>
    rho (x 0)) :: mr1)) ++ acc43 := by
      simp [accR3, accR2, accR1, List.append_assoc]
    rw [hm, idxGetG_append _ acc43 81 (by omega), show (81:Nat) = acc42.length + md43.length from by
      simp [hl42, hld43]]
    exact get_head_lp fd43 md43 acc42
  · have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2)) ++ accR1 :=
    by simp [accR3, accR2, List.append_assoc]
    rw [hm, idxGetG_append _ accR1 84 (by omega), show (84:Nat) = acc43.length + mr1.length from by
      simp [hl43, hlr1]]
    exact get_head_lp _ mr1 acc43
  · rw [idxGetG_append _ accR2 87 (by omega), show (87:Nat) = accR1.length + mr2.length from by simp
    [hlR1, hlr2]]
    exact get_head_lp _ mr2 accR1
  · rw [show (90:Nat) = accR2.length + mr3.length from by simp [hlR2, hlr3]]
    exact get_head_lp _ mr3 accR2

private theorem fold_simplex_block_91
    (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : SimplexPreInv acc) (hl91 : acc.length = 91)
    (go0 : ∀ m idx, idx < 91 → idxGetG (m ++ acc) idx = idxGetG acc idx)
    (A1 A2 A3 D42 D43 : (Fin 6 → ℝ) → ℝ)
    (ha1 : idxGetG acc 29 = some A1)
    (ha2 : idxGetG acc 31 = some A2)
    (ha3 : idxGetG acc 33 = some A3)
    (hd42 : idxGetG acc 72 = some D42)
    (hd43 : idxGetG acc 81 = some D43)
    (n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 : (Fin 6 → ℝ) → ℝ)
    (n103 n104 n105 n106 n107 n108 n109 n110 n111 n112 n113 : (Fin 6 → ℝ) → ℝ)
    (h91 : n91 = fun x : Fin 6 → ℝ => (x 1 * x 1) * (x 2 * x 2))
    (h92 : n92 = fun x => 4 * n91 x)
    (h93 : n93 = fun x => A1 x * A1 x)
    (h94 : n94 = fun x => n92 x - n93 x)
    (h95 : n95 = fun x => 2 * A1 x)
    (h96 : n96 = fun x => (n94 x)⁻¹)
    (h97 : n97 = fun x : Fin 6 → ℝ => x 1 * x 2)
    (h98 : n98 = fun x => x 0 * n97 x)
    (h99 : n99 = fun x => rho (x 0) * n98 x)
    (h100 : n100 = fun x => 2 * n99 x)
    (h101 : n101 = fun x => n100 x * n94 x)
    (h102 : n102 = fun x => rho (x 1) * x 2)
    (h103 : n103 = fun x => D42 x * A1 x)
    (h104 : n104 = fun x => A3 x * n94 x)
    (h105 : n105 = fun x => n103 x - n104 x)
    (h106 : n106 = fun x => n102 x * n105 x)
    (h107 : n107 = fun x => rho (x 2) * x 1)
    (h108 : n108 = fun x => D43 x * A1 x)
    (h109 : n109 = fun x => A2 x * n94 x)
    (h110 : n110 = fun x => n108 x - n109 x)
    (h111 : n111 = fun x => n107 x * n110 x)
    (h112 : n112 = fun x => n106 x + n111 x)
    (h113 : n113 = fun x => n101 x + n112 x) :
    FoldI evalLpFunI
      [mk2 4 7 8, mk2 4 16 91, mk2 4 29 29, mk2 3 92 93, mk2 4 14 29, mk2 5 94 0,
       mk2 4 1 2, mk2 4 0 97, mk2 4 84 98, mk2 4 14 99, mk2 4 100 94, mk2 4 87 2,
       mk2 4 72 29, mk2 4 33 94, mk2 3 103 104, mk2 4 102 105, mk2 4 90 1, mk2 4 81 29,
       mk2 4 31 94, mk2 3 108 109, mk2 4 107 110, mk2 2 106 111, mk2 2 101 112] acc = some (
        [n113, n112, n111, n110, n109, n108, n107, n106, n105, n104, n103, n102,
        n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91] ++ acc) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl))))))))))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [hx_at hinv.toLpPreludeInv 1 7, hx_at
    hinv.toLpPreludeInv 2 8, h91]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 16 (by omega), hinv.hc4, show (91:Nat) = 91
    + [].length from rfl, lp_hd acc hl91 n91 [], h92]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 29 (by omega), ha1, h93]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (92:Nat) = 91 + [n91].length from rfl, lp_st
    acc hl91 n92 [n93] _, show (93:Nat) = 91 + [n92, n91].length from rfl, lp_hd acc hl91 n93 _,
    h94]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 14 (by omega), hinv.hc2, go0 _ 29 (by
    omega), ha1, h95]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (94:Nat) = 91 + [n93, n92, n91].length from
    rfl, lp_st acc hl91 n94 [n95] _, h96]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 1 (by omega), hy_at hinv.toLpPreludeInv 1 1,
    go0 _ 2 (by omega), hy_at hinv.toLpPreludeInv 2 2, h97]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy_at hinv.toLpPreludeInv 0 0,
    show (97:Nat) = 91 + [n96, n95, n94, n93, n92, n91].length from rfl, lp_hd acc hl91 n97 _,
    h98]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 84 (by omega), hinv.he1, show (98:Nat) = 91
    + [n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_hd acc hl91 n98 _, h99]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 14 (by omega), hinv.hc2, show (99:Nat) = 91
    + [n98, n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_hd acc hl91 n99 _, h100]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (100:Nat) = 91 + [n99, n98, n97, n96, n95,
    n94, n93, n92, n91].length from rfl, lp_hd acc hl91 n100 _, show (94:Nat) = 91 + [n93, n92,
    n91].length from rfl, lp_st acc hl91 n94 [n100, n99, n98, n97, n96, n95] _, h101]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 87 (by omega), hinv.he2, go0 _ 2 (by omega),
    hy_at hinv.toLpPreludeInv 2 2, h102]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 72 (by omega), hd42, go0 _ 29 (by
    omega), ha1, h103]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 33 (by omega), ha3, show (94:Nat) = 91
    + [n93, n92, n91].length from rfl, lp_st acc hl91 n94 [n103, n102, n101, n100, n99, n98, n97,
    n96, n95] _, h104]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (103:Nat) = 91 + [n102, n101, n100, n99, n98,
    n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_st acc hl91 n103 [n104] _, show
    (104:Nat) = 91 + [n103, n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length
    from rfl, lp_hd acc hl91 n104 _, h105]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (102:Nat) = 91 + [n101, n100, n99, n98, n97,
    n96, n95, n94, n93, n92, n91].length from rfl, lp_st acc hl91 n102 [n105, n104, n103] _, show
    (105:Nat) = 91 + [n104, n103, n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92,
    n91].length from rfl, lp_hd acc hl91 n105 _, h106]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 90 (by omega), hinv.he3, go0 _ 1 (by omega),
    hy_at hinv.toLpPreludeInv 1 1, h107]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 81 (by omega), hd43, go0 _ 29 (by
    omega), ha1, h108]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 31 (by omega), ha2, show (94:Nat) = 91
    + [n93, n92, n91].length from rfl, lp_st acc hl91 n94 [n108, n107, n106, n105, n104, n103,
    n102, n101, n100, n99, n98, n97, n96, n95] _, h109]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (108:Nat) = 91 + [n107, n106, n105, n104,
    n103, n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_st
    acc hl91 n108 [n109] _, show (109:Nat) = 91 + [n108, n107, n106, n105, n104, n103, n102, n101,
    n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_hd acc hl91 n109 _,
    h110]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (107:Nat) = 91 + [n106, n105, n104, n103,
    n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_st acc hl91
    n107 [n110, n109, n108] _, show (110:Nat) = 91 + [n109, n108, n107, n106, n105, n104, n103,
    n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_hd acc hl91
    n110 _, h111]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (106:Nat) = 91 + [n105, n104, n103, n102,
    n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl, lp_st acc hl91 n106
    [n111, n110, n109, n108, n107] _, show (111:Nat) = 91 + [n110, n109, n108, n107, n106, n105,
    n104, n103, n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl,
    lp_hd acc hl91 n111 _, h112]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (101:Nat) = 91 + [n100, n99, n98, n97, n96,
    n95, n94, n93, n92, n91].length from rfl, lp_st acc hl91 n101 [n112, n111, n110, n109, n108,
    n107, n106, n105, n104, n103, n102] _, show (112:Nat) = 91 + [n111, n110, n109, n108, n107,
    n106, n105, n104, n103, n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length
    from rfl, lp_hd acc hl91 n112 _, h113]

private theorem fold_simplex_block_114
    (accA acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : SimplexPreInv acc) (hlA : accA.length = 114)
    (goA : ∀ m idx, idx < 91 → idxGetG (m ++ accA) idx = idxGetG acc idx)
    (A1 A2 A3 D42 D43 n95 n100 : (Fin 6 → ℝ) → ℝ)
    (ha1 : idxGetG acc 29 = some A1)
    (ha2 : idxGetG acc 31 = some A2)
    (ha3 : idxGetG acc 33 = some A3)
    (hd42 : idxGetG acc 72 = some D42)
    (hd43 : idxGetG acc 81 = some D43)
    (g95 : ∀ m, idxGetG (m ++ accA) 95 = some n95)
    (g100 : ∀ m, idxGetG (m ++ accA) 100 = some n100)
    (n114 n115 n116 n117 n118 n119 n120 n121 n122 n123 n124 n125 : (Fin 6 → ℝ) → ℝ)
    (n126 n127 n128 n129 n130 n131 n132 : (Fin 6 → ℝ) → ℝ)
    (h114 : n114 = fun x => n100 x * n95 x)
    (h115 : n115 = fun x => rho (x 1) * x 2)
    (h116 : n116 = fun x => A3 x * A1 x)
    (h117 : n117 = fun x => n116 x + D42 x)
    (h118 : n118 = fun x => n115 x * n117 x)
    (h119 : n119 = fun x => n114 x - n118 x)
    (h120 : n120 = fun x => rho (x 2) * x 1)
    (h121 : n121 = fun x => A2 x * A1 x)
    (h122 : n122 = fun x => n121 x + D43 x)
    (h123 : n123 = fun x => n120 x * n122 x)
    (h124 : n124 = fun x => n119 x - n123 x)
    (h125 : n125 = fun x : Fin 6 → ℝ => (x 1 * x 1) * x 2)
    (h126 : n126 = fun x => 2 * n125 x)
    (h127 : n127 = fun x : Fin 6 → ℝ => x 1 * x 2)
    (h128 : n128 = fun x => rho (x 2) * n127 x)
    (h129 : n129 = fun x => 2 * n128 x)
    (h130 : n130 = fun x => rho (x 1) * A1 x)
    (h131 : n131 = fun x => n129 x - n130 x)
    (h132 : n132 = fun x => n126 x * n131 x) :
    FoldI evalLpFunI
      [mk2 4 100 95, mk2 4 87 2, mk2 4 33 29, mk2 2 116 72, mk2 4 115 117, mk2 3 114 118,
       mk2 4 90 1, mk2 4 31 29, mk2 2 121 81, mk2 4 120 122, mk2 3 119 123,
       mk2 4 7 2, mk2 4 14 125, mk2 4 1 2, mk2 4 90 127, mk2 4 14 128, mk2 4 87 29,
       mk2 3 129 130, mk2 4 126 131] accA = some (
        [n132, n131, n130, n129, n128, n127, n126, n125, n124, n123, n122, n121,
        n120, n119, n118, n117, n116, n115, n114] ++ accA) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl))))))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show accA = [] ++ accA from rfl, g100 [], g95 [],
    h114]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 87 (by omega), hinv.he2, goA _ 2 (by omega),
    hy_at hinv.toLpPreludeInv 2 2, h115]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 33 (by omega), ha3, goA _ 29 (by
    omega), ha1, h116]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (116:Nat) = 114 + [n115, n114].length from
    rfl, lp_hd accA hlA n116 _, goA _ 72 (by omega), hd42, h117]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (115:Nat) = 114 + [n114].length from rfl,
    lp_st accA hlA n115 [n117, n116] _, show (117:Nat) = 114 + [n116, n115, n114].length from rfl,
    lp_hd accA hlA n117 _, h118]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (114:Nat) = 114 + [].length from rfl, lp_st
    accA hlA n114 [n118, n117, n116, n115] [], show (118:Nat) = 114 + [n117, n116, n115,
    n114].length from rfl, lp_hd accA hlA n118 _, h119]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 90 (by omega), hinv.he3, goA _ 1 (by omega),
    hy_at hinv.toLpPreludeInv 1 1, h120]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 31 (by omega), ha2, goA _ 29 (by
    omega), ha1, h121]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (121:Nat) = 114 + [n120, n119, n118, n117,
    n116, n115, n114].length from rfl, lp_hd accA hlA n121 _, goA _ 81 (by omega), hd43,
    h122]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (120:Nat) = 114 + [n119, n118, n117, n116,
    n115, n114].length from rfl, lp_st accA hlA n120 [n122, n121] _, show (122:Nat) = 114 + [n121,
    n120, n119, n118, n117, n116, n115, n114].length from rfl, lp_hd accA hlA n122 _, h123]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (119:Nat) = 114 + [n118, n117, n116, n115,
    n114].length from rfl, lp_st accA hlA n119 [n123, n122, n121, n120] _, show (123:Nat) = 114 +
    [n122, n121, n120, n119, n118, n117, n116, n115, n114].length from rfl, lp_hd accA hlA n123 _,
    h124]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 7 (by omega), hx_at hinv.toLpPreludeInv 1 7,
    goA _ 2 (by omega), hy_at hinv.toLpPreludeInv 2 2, h125]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 14 (by omega), hinv.hc2, show (125:Nat) =
    114 + [n124, n123, n122, n121, n120, n119, n118, n117, n116, n115, n114].length from rfl,
    lp_hd accA hlA n125 _, h126]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 1 (by omega), hy_at hinv.toLpPreludeInv 1 1,
    goA _ 2 (by omega), hy_at hinv.toLpPreludeInv 2 2, h127]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 90 (by omega), hinv.he3, show (127:Nat) =
    114 + [n126, n125, n124, n123, n122, n121, n120, n119, n118, n117, n116, n115, n114].length
    from rfl, lp_hd accA hlA n127 _, h128]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 14 (by omega), hinv.hc2, show (128:Nat) =
    114 + [n127, n126, n125, n124, n123, n122, n121, n120, n119, n118, n117, n116, n115,
    n114].length from rfl, lp_hd accA hlA n128 _, h129]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goA _ 87 (by omega), hinv.he2, goA _ 29 (by
    omega), ha1, h130]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (129:Nat) = 114 + [n128, n127, n126, n125,
    n124, n123, n122, n121, n120, n119, n118, n117, n116, n115, n114].length from rfl, lp_st accA
    hlA n129 [n130] _, show (130:Nat) = 114 + [n129, n128, n127, n126, n125, n124, n123, n122,
    n121, n120, n119, n118, n117, n116, n115, n114].length from rfl, lp_hd accA hlA n130 _, h131]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (126:Nat) = 114 + [n125, n124, n123, n122,
    n121, n120, n119, n118, n117, n116, n115, n114].length from rfl, lp_st accA hlA n126 [n131,
    n130, n129, n128, n127] _, show (131:Nat) = 114 + [n130, n129, n128, n127, n126, n125, n124,
    n123, n122, n121, n120, n119, n118, n117, n116, n115, n114].length from rfl, lp_hd accA hlA
    n131 _, h132]

private theorem fold_simplex_block_133
    (accB acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : SimplexPreInv acc) (hlB : accB.length = 133)
    (goB : ∀ m idx, idx < 91 → idxGetG (m ++ accB) idx = idxGetG acc idx)
    (D41 D42 InvD x4s y4s n94 n95 n96 n113 n124 n132 : (Fin 6 → ℝ) → ℝ)
    (hd41 : idxGetG acc 63 = some D41)
    (hd42 : idxGetG acc 72 = some D42)
    (hInvD : idxGetG acc 49 = some InvD)
    (hx4 : idxGetG acc 27 = some x4s)
    (hy4 : idxGetG acc 26 = some y4s)
    (g94B : ∀ m, idxGetG (m ++ accB) 94 = some n94)
    (g95B : ∀ m, idxGetG (m ++ accB) 95 = some n95)
    (g96B : ∀ m, idxGetG (m ++ accB) 96 = some n96)
    (g113B : ∀ m, idxGetG (m ++ accB) 113 = some n113)
    (g124B : ∀ m, idxGetG (m ++ accB) 124 = some n124)
    (g132B : ∀ m, idxGetG (m ++ accB) 132 = some n132)
    (hqhalf : (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2)
    (n133 n134 n135 n136 n137 n138 n139 n140 n141 n142 n143 n144 : (Fin 6 → ℝ) → ℝ)
    (n145 n146 n147 n148 n149 n150 n151 n152 n153 n154 : (Fin 6 → ℝ) → ℝ)
    (h133 : n133 = fun x => 2 * n95 x)
    (h134 : n134 = fun x => n133 x * n96 x)
    (h135 : n135 = fun x => D41 x * InvD x)
    (h136 : n136 = fun x => n134 x + n135 x)
    (h137 : n137 = fun x => x4s x * n136 x)
    (h138 : n138 = fun x => n137 x - 1)
    (h139 : n139 = fun x => n113 x * n138 x)
    (h140 : n140 = fun x => 2 * x4s x)
    (h141 : n141 = fun x => n140 x * n124 x)
    (h142 : n142 = fun x => n139 x - n141 x)
    (h143 : n143 = fun x => y4s x * x 4)
    (h144 : n144 = fun x => 4 * n143 x)
    (h145 : n145 = fun x => D42 x * InvD x)
    (h146 : n146 = fun x => n113 x * n145 x)
    (h147 : n147 = fun _ : Fin 6 → ℝ => (1 / 2 : ℝ))
    (h148 : n148 = fun x => n146 x * n147 x)
    (h149 : n149 = fun x => n132 x - n148 x)
    (h150 : n150 = fun x => n144 x * n149 x)
    (h151 : n151 = fun x => n142 x + n150 x)
    (h152 : n152 = fun x => x 1 * n94 x)
    (h153 : n153 = fun x => (n152 x)⁻¹)
    (h154 : n154 = fun x => n151 x * n153 x) :
    FoldI evalLpFunI
      [mk2 4 14 95, mk2 4 133 96, mk2 4 63 49, mk2 2 134 135, mk2 4 27 136, mk2 3 137 13,
       mk2 4 113 138, mk2 4 14 27, mk2 4 140 124, mk2 3 139 141, mk2 4 26 4, mk2 4 16 143,
       mk2 4 72 49, mk2 4 113 145, mkc ⟨1, 1⟩, mk2 4 146 147, mk2 3 132 148, mk2 4 144 149,
       mk2 2 142 150, mk2 4 1 94, mk2 5 152 0, mk2 4 151 153] accB = some (
        n154 :: [n153, n152, n151, n150, n149, n148, n147, n146, n145, n144, n143, n142,
        n141, n140, n139, n138, n137, n136, n135, n134, n133] ++ accB) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ rfl)))))))))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show accB = [] ++ accB from rfl, goB [] 14 (by
    omega), hinv.hc2, g95B [], h133]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (133:Nat) = 133 + [].length from rfl, lp_hd
    accB hlB n133 [], g96B _, h134]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 63 (by omega), hd41, goB _ 49 (by
    omega), hInvD, h135]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (134:Nat) = 133 + [n133].length from rfl,
    lp_st accB hlB n134 [n135] _, show (135:Nat) = 133 + [n134, n133].length from rfl, lp_hd accB
    hlB n135 _, h136]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 27 (by omega), hx4, show (136:Nat) =
    133 + [n135, n134, n133].length from rfl, lp_hd accB hlB n136 _, h137]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (137:Nat) = 133 + [n136, n135, n134,
    n133].length from rfl, lp_hd accB hlB n137 _, goB _ 13 (by omega), hinv.hc1, h138]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [g113B _, show (138:Nat) = 133 + [n137, n136, n135,
    n134, n133].length from rfl, lp_hd accB hlB n138 _, h139]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 14 (by omega), hinv.hc2, goB _ 27 (by
    omega), hx4, h140]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (140:Nat) = 133 + [n139, n138, n137, n136,
    n135, n134, n133].length from rfl, lp_hd accB hlB n140 _, g124B _, h141]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (139:Nat) = 133 + [n138, n137, n136, n135,
    n134, n133].length from rfl, lp_st accB hlB n139 [n141, n140] _, show (141:Nat) = 133 + [n140,
    n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_hd accB hlB n141 _, h142]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 26 (by omega), hy4, goB _ 4 (by omega),
    hy_at hinv.toLpPreludeInv 4 4, h143]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 16 (by omega), hinv.hc4, show (143:Nat) =
    133 + [n142, n141, n140, n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_hd accB
    hlB n143 _, h144]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 72 (by omega), hd42, goB _ 49 (by
    omega), hInvD, h145]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [g113B _, show (145:Nat) = 133 + [n144, n143, n142,
    n141, n140, n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_hd accB hlB n145 _,
    h146]
  · simp only [evalLpFunI, evalLpFun, mkc, h147, hqhalf]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (146:Nat) = 133 + [n145, n144, n143, n142,
    n141, n140, n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_st accB hlB n146
    [n147] _, show (147:Nat) = 133 + [n146, n145, n144, n143, n142, n141, n140, n139, n138, n137,
    n136, n135, n134, n133].length from rfl, lp_hd accB hlB n147 _, h148]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [g132B _, show (148:Nat) = 133 + [n147, n146, n145,
    n144, n143, n142, n141, n140, n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_hd
    accB hlB n148 _, h149]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (144:Nat) = 133 + [n143, n142, n141, n140,
    n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_st accB hlB n144 [n149, n148,
    n147, n146, n145] _, show (149:Nat) = 133 + [n148, n147, n146, n145, n144, n143, n142, n141,
    n140, n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_hd accB hlB n149 _, h150]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (142:Nat) = 133 + [n141, n140, n139, n138,
    n137, n136, n135, n134, n133].length from rfl, lp_st accB hlB n142 [n150, n149, n148, n147,
    n146, n145, n144, n143] _, show (150:Nat) = 133 + [n149, n148, n147, n146, n145, n144, n143,
    n142, n141, n140, n139, n138, n137, n136, n135, n134, n133].length from rfl, lp_hd accB hlB
    n150 _, h151]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [goB _ 1 (by omega), hy_at hinv.toLpPreludeInv 1 1,
    g94B _, h152]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (152:Nat) = 133 + [n151, n150, n149, n148,
    n147, n146, n145, n144, n143, n142, n141, n140, n139, n138, n137, n136, n135, n134,
    n133].length from rfl, lp_hd accB hlB n152 _, h153]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (151:Nat) = 133 + [n150, n149, n148, n147,
    n146, n145, n144, n143, n142, n141, n140, n139, n138, n137, n136, n135, n134, n133].length
    from rfl, lp_st accB hlB n151 [n153, n152] _, show (153:Nat) = 133 + [n152, n151, n150, n149,
    n148, n147, n146, n145, n144, n143, n142, n141, n140, n139, n138, n137, n136, n135, n134,
    n133].length from rfl, lp_hd accB hlB n153 _, h154]

private theorem fold_simplex_part4 (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : SimplexPreInv acc) :
    let bPart4 : List (OxI.NNode 6) := [
      mk2 4 7 8, mk2 4 16 91, mk2 4 29 29, mk2 3 92 93, mk2 4 14 29, mk2 5 94 0,
      mk2 4 1 2, mk2 4 0 97, mk2 4 84 98, mk2 4 14 99, mk2 4 100 94, mk2 4 87 2,
      mk2 4 72 29, mk2 4 33 94, mk2 3 103 104, mk2 4 102 105, mk2 4 90 1, mk2 4 81 29,
      mk2 4 31 94, mk2 3 108 109, mk2 4 107 110, mk2 2 106 111, mk2 2 101 112,
      mk2 4 100 95, mk2 4 87 2, mk2 4 33 29, mk2 2 116 72, mk2 4 115 117, mk2 3 114 118,
      mk2 4 90 1, mk2 4 31 29, mk2 2 121 81, mk2 4 120 122, mk2 3 119 123,
      mk2 4 7 2, mk2 4 14 125, mk2 4 1 2, mk2 4 90 127, mk2 4 14 128, mk2 4 87 29,
      mk2 3 129 130, mk2 4 126 131, mk2 4 14 95, mk2 4 133 96, mk2 4 63 49, mk2 2 134 135,
      mk2 4 27 136, mk2 3 137 13, mk2 4 113 138, mk2 4 14 27, mk2 4 140 124, mk2 3 139 141,
      mk2 4 26 4, mk2 4 16 143, mk2 4 72 49, mk2 4 113 145, mkc ⟨1, 1⟩, mk2 4 146 147,
      mk2 3 132 148, mk2 4 144 149, mk2 2 142 150, mk2 4 1 94, mk2 5 152 0, mk2 4 151 153]
    ∃ f44_45 more, FoldI evalLpFunI bPart4 acc = some (f44_45 :: more ++ acc) ∧
      more.length = 63 ∧
      (∀ x,
        let y1 := x 0; let y2 := x 1; let y3 := x 2
        let y4 := 25 / 4 - x 4 - x 5; let y5 := x 4; let y6 := x 5
        let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
        let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
        let a1 := x2 + x3 - x4; let u4 := 4 * (x2 * x3) - a1 * a1
        let D := deltaY y1 y2 y3 y4 y5 y6; let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let M4 := mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6
        let dM4_dx5 := (2 * (x2 * y3)) * (2 * (rho y3 * (y2 * y3)) - rho y2 * a1)
        let t44_num := pureConcCore y1 y2 y3 y4 y5 y6
        let t45_num := (4 * (y4 * y5)) * (dM4_dx5 - (M4 * (d42 * D⁻¹)) * (1 / 2))
        f44_45 x = (t44_num + t45_num) * (y2 * u4)⁻¹) := by
  intro bPart4
  have hl91 : acc.length = 91 := hinv.hlen91
  have hqhalf : (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 := by norm_num [qrToQ_eq_real]
  set y4s : (Fin 6 → ℝ) → ℝ := fun x => 25 / 4 - x 4 - x 5
  set x4s : (Fin 6 → ℝ) → ℝ := fun x => y4s x * y4s x
  set A1 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1 + x 2 * x 2 - x4s x
  set A2 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 2 * x 2 - x 4 * x 4
  set A3 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1 - x 5 * x 5
  set D : (Fin 6 → ℝ) → ℝ := fun x => deltaY (x 0) (x 1) (x 2) (y4s x) (x 4) (x 5)
  set InvD : (Fin 6 → ℝ) → ℝ := fun x => (D x)⁻¹
  set D41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x4s x) (x 4 * x
    4) (x 5 * x 5)
  set D42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5
    * x 5) (x4s x)
  set D43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x4s
    x) (x 4 * x 4)
  -- Chunk A: nodes 91..113 (23 nodes -> u4=94, up4=95, inv_u4=96, c1_4=100, M4=113)
  obtain ⟨n91, h91⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 1 * x 1) * (x 2 * x 2))
  obtain ⟨n92, h92⟩ := opaque_fn (fun x => 4 * n91 x)
  obtain ⟨n93, h93⟩ := opaque_fn (fun x => A1 x * A1 x)
  obtain ⟨n94, h94⟩ := opaque_fn (fun x => n92 x - n93 x)
  obtain ⟨n95, h95⟩ := opaque_fn (fun x => 2 * A1 x)
  obtain ⟨n96, h96⟩ := opaque_fn (fun x => (n94 x)⁻¹)
  obtain ⟨n97, h97⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * x 2)
  obtain ⟨n98, h98⟩ := opaque_fn (fun x => x 0 * n97 x)
  obtain ⟨n99, h99⟩ := opaque_fn (fun x => rho (x 0) * n98 x)
  obtain ⟨n100, h100⟩ := opaque_fn (fun x => 2 * n99 x)
  obtain ⟨n101, h101⟩ := opaque_fn (fun x => n100 x * n94 x)
  obtain ⟨n102, h102⟩ := opaque_fn (fun x => rho (x 1) * x 2)
  obtain ⟨n103, h103⟩ := opaque_fn (fun x => D42 x * A1 x)
  obtain ⟨n104, h104⟩ := opaque_fn (fun x => A3 x * n94 x)
  obtain ⟨n105, h105⟩ := opaque_fn (fun x => n103 x - n104 x)
  obtain ⟨n106, h106⟩ := opaque_fn (fun x => n102 x * n105 x)
  obtain ⟨n107, h107⟩ := opaque_fn (fun x => rho (x 2) * x 1)
  obtain ⟨n108, h108⟩ := opaque_fn (fun x => D43 x * A1 x)
  obtain ⟨n109, h109⟩ := opaque_fn (fun x => A2 x * n94 x)
  obtain ⟨n110, h110⟩ := opaque_fn (fun x => n108 x - n109 x)
  obtain ⟨n111, h111⟩ := opaque_fn (fun x => n107 x * n110 x)
  obtain ⟨n112, h112⟩ := opaque_fn (fun x => n106 x + n111 x)
  obtain ⟨n113, h113⟩ := opaque_fn (fun x => n101 x + n112 x)
  set mA := [n113, n112, n111, n110, n109, n108, n107, n106, n105, n104, n103, n102, n101, n100,
    n99, n98, n97, n96, n95, n94, n93, n92, n91]
  have go0 : ∀ m idx, idx < 91 → idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx h =>
    idxGetG_append m acc idx (by omega)
  have hfA := fold_simplex_block_91 acc hinv hl91 go0
    A1 A2 A3 D42 D43
    hinv.ha1 hinv.ha2 hinv.ha3 hinv.hd42 hinv.hd43
    n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102
    n103 n104 n105 n106 n107 n108 n109 n110 n111 n112 n113
    h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104
    h105 h106 h107 h108 h109 h110 h111 h112 h113
  set accA := mA ++ acc
  have hlA : accA.length = 114 := by simp [accA, mA, hl91]
  have goA : ∀ m idx, idx < 91 → idxGetG (m ++ accA) idx = idxGetG acc idx := fun m idx h => by
    rw
      [show m ++ accA = (m ++ mA) ++ acc by simp [accA, List.append_assoc]]
    exact go0 _ idx h
  have g94 : ∀ m, idxGetG (m ++ accA) 94 = some n94 := fun m => by
    rw [idxGetG_append m accA 94 (by
      omega), show (94:Nat) = 91 + [n93, n92, n91].length from rfl]
    exact lp_st acc hl91 n94 [n113,
      n112, n111, n110, n109, n108, n107, n106, n105, n104, n103, n102, n101, n100, n99, n98, n97,
      n96, n95] _
  have g95 : ∀ m, idxGetG (m ++ accA) 95 = some n95 := fun m => by
    rw [idxGetG_append m accA 95 (by
      omega), show (95:Nat) = 91 + [n94, n93, n92, n91].length from rfl]
    exact lp_st acc hl91 n95
      [n113, n112, n111, n110, n109, n108, n107, n106, n105, n104, n103, n102, n101, n100, n99, n98,
      n97, n96] _
  have g96 : ∀ m, idxGetG (m ++ accA) 96 = some n96 := fun m => by
    rw [idxGetG_append m accA 96 (by
      omega), show (96:Nat) = 91 + [n95, n94, n93, n92, n91].length from rfl]
    exact lp_st acc hl91
      n96 [n113, n112, n111, n110, n109, n108, n107, n106, n105, n104, n103, n102, n101, n100, n99,
      n98, n97] _
  have g100 : ∀ m, idxGetG (m ++ accA) 100 = some n100 := fun m => by
    rw [idxGetG_append m accA 100
      (by omega), show (100:Nat) = 91 + [n99, n98, n97, n96, n95, n94, n93, n92, n91].length from
      rfl]
    exact lp_st acc hl91 n100 [n113, n112, n111, n110, n109, n108, n107, n106, n105, n104,
      n103, n102, n101] _
  have g113 : ∀ m, idxGetG (m ++ accA) 113 = some n113 := fun m => by
    rw [idxGetG_append m accA 113
      (by omega), show (113:Nat) = 91 + [n112, n111, n110, n109, n108, n107, n106, n105, n104, n103,
      n102, n101, n100, n99, n98, n97, n96, n95, n94, n93, n92, n91].length from rfl]
    exact lp_hd acc
      hl91 n113 _
  -- Chunk B: nodes 114..132 (19 nodes -> Mp4=124, dM4_dx5=132)
  obtain ⟨n114, h114⟩ := opaque_fn (fun x => n100 x * n95 x)
  obtain ⟨n115, h115⟩ := opaque_fn (fun x => rho (x 1) * x 2)
  obtain ⟨n116, h116⟩ := opaque_fn (fun x => A3 x * A1 x)
  obtain ⟨n117, h117⟩ := opaque_fn (fun x => n116 x + D42 x)
  obtain ⟨n118, h118⟩ := opaque_fn (fun x => n115 x * n117 x)
  obtain ⟨n119, h119⟩ := opaque_fn (fun x => n114 x - n118 x)
  obtain ⟨n120, h120⟩ := opaque_fn (fun x => rho (x 2) * x 1)
  obtain ⟨n121, h121⟩ := opaque_fn (fun x => A2 x * A1 x)
  obtain ⟨n122, h122⟩ := opaque_fn (fun x => n121 x + D43 x)
  obtain ⟨n123, h123⟩ := opaque_fn (fun x => n120 x * n122 x)
  obtain ⟨n124, h124⟩ := opaque_fn (fun x => n119 x - n123 x)
  obtain ⟨n125, h125⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 1 * x 1) * x 2)
  obtain ⟨n126, h126⟩ := opaque_fn (fun x => 2 * n125 x)
  obtain ⟨n127, h127⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * x 2)
  obtain ⟨n128, h128⟩ := opaque_fn (fun x => rho (x 2) * n127 x)
  obtain ⟨n129, h129⟩ := opaque_fn (fun x => 2 * n128 x)
  obtain ⟨n130, h130⟩ := opaque_fn (fun x => rho (x 1) * A1 x)
  obtain ⟨n131, h131⟩ := opaque_fn (fun x => n129 x - n130 x)
  obtain ⟨n132, h132⟩ := opaque_fn (fun x => n126 x * n131 x)
  set mB := [n132, n131, n130, n129, n128, n127, n126, n125, n124, n123, n122, n121, n120, n119,
    n118, n117, n116, n115, n114]
  have hfB := fold_simplex_block_114 accA acc hinv hlA goA
    A1 A2 A3 D42 D43 n95 n100
    hinv.ha1 hinv.ha2 hinv.ha3 hinv.hd42 hinv.hd43 g95 g100
    n114 n115 n116 n117 n118 n119 n120 n121 n122 n123 n124 n125
    n126 n127 n128 n129 n130 n131 n132
    h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127
    h128 h129 h130 h131 h132
  set accB := mB ++ accA
  have hlB : accB.length = 133 := by simp [accB, mB, hlA]
  have goB : ∀ m idx, idx < 91 → idxGetG (m ++ accB) idx = idxGetG acc idx := fun m idx h => by
    rw
      [show m ++ accB = (m ++ mB) ++ accA by simp [accB, List.append_assoc]]
    exact goA _ idx h
  have g94B : ∀ m, idxGetG (m ++ accB) 94 = some n94 := fun m => by
    rw [show m ++ accB = (m ++ mB)
      ++ accA by simp [accB, List.append_assoc]]
    exact g94 _
  have g95B : ∀ m, idxGetG (m ++ accB) 95 = some n95 := fun m => by
    rw [show m ++ accB = (m ++ mB)
      ++ accA by simp [accB, List.append_assoc]]
    exact g95 _
  have g96B : ∀ m, idxGetG (m ++ accB) 96 = some n96 := fun m => by
    rw [show m ++ accB = (m ++ mB)
      ++ accA by simp [accB, List.append_assoc]]
    exact g96 _
  have g113B : ∀ m, idxGetG (m ++ accB) 113 = some n113 := fun m => by
    rw [show m ++ accB = (m ++
      mB) ++ accA by simp [accB, List.append_assoc]]
    exact g113 _
  have g124B : ∀ m, idxGetG (m ++ accB) 124 = some n124 := fun m => by
    rw [idxGetG_append m accB 124
      (by omega), show (124:Nat) = 114 + [n123, n122, n121, n120, n119, n118, n117, n116, n115,
      n114].length from rfl]
    exact lp_st accA hlA n124 [n132, n131, n130, n129, n128, n127, n126,
      n125] _
  have g132B : ∀ m, idxGetG (m ++ accB) 132 = some n132 := fun m => by
    rw [idxGetG_append m accB 132
      (by omega), show (132:Nat) = 114 + [n131, n130, n129, n128, n127, n126, n125, n124, n123,
        n122,
      n121, n120, n119, n118, n117, n116, n115, n114].length from rfl]
    exact lp_hd accA hlA n132 _
  -- Chunk C: nodes 133..154 (22 nodes -> t44_45=154)
  obtain ⟨n133, h133⟩ := opaque_fn (fun x => 2 * n95 x)
  obtain ⟨n134, h134⟩ := opaque_fn (fun x => n133 x * n96 x)
  obtain ⟨n135, h135⟩ := opaque_fn (fun x => D41 x * InvD x)
  obtain ⟨n136, h136⟩ := opaque_fn (fun x => n134 x + n135 x)
  obtain ⟨n137, h137⟩ := opaque_fn (fun x => x4s x * n136 x)
  obtain ⟨n138, h138⟩ := opaque_fn (fun x => n137 x - 1)
  obtain ⟨n139, h139⟩ := opaque_fn (fun x => n113 x * n138 x)
  obtain ⟨n140, h140⟩ := opaque_fn (fun x => 2 * x4s x)
  obtain ⟨n141, h141⟩ := opaque_fn (fun x => n140 x * n124 x)
  obtain ⟨n142, h142⟩ := opaque_fn (fun x => n139 x - n141 x)
  obtain ⟨n143, h143⟩ := opaque_fn (fun x => y4s x * x 4)
  obtain ⟨n144, h144⟩ := opaque_fn (fun x => 4 * n143 x)
  obtain ⟨n145, h145⟩ := opaque_fn (fun x => D42 x * InvD x)
  obtain ⟨n146, h146⟩ := opaque_fn (fun x => n113 x * n145 x)
  obtain ⟨n147, h147⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (1 / 2 : ℝ))
  obtain ⟨n148, h148⟩ := opaque_fn (fun x => n146 x * n147 x)
  obtain ⟨n149, h149⟩ := opaque_fn (fun x => n132 x - n148 x)
  obtain ⟨n150, h150⟩ := opaque_fn (fun x => n144 x * n149 x)
  obtain ⟨n151, h151⟩ := opaque_fn (fun x => n142 x + n150 x)
  obtain ⟨n152, h152⟩ := opaque_fn (fun x => x 1 * n94 x)
  obtain ⟨n153, h153⟩ := opaque_fn (fun x => (n152 x)⁻¹)
  obtain ⟨n154, h154⟩ := opaque_fn (fun x => n151 x * n153 x)
  set mC := [n153, n152, n151, n150, n149, n148, n147, n146, n145, n144, n143, n142, n141, n140,
    n139, n138, n137, n136, n135, n134, n133]
  have hfC := fold_simplex_block_133 accB acc hinv hlB goB
    D41 D42 InvD x4s y4s n94 n95 n96 n113 n124 n132
    hinv.hd41 hinv.hd42 hinv.hInvD hinv.hx4 hinv.hy4 g94B g95B g96B g113B g124B g132B hqhalf
    n133 n134 n135 n136 n137 n138 n139 n140 n141 n142 n143 n144
    n145 n146 n147 n148 n149 n150 n151 n152 n153 n154
    h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146
    h147 h148 h149 h150 h151 h152 h153 h154
  refine ⟨n154, mC ++ mB ++ mA, ?_, rfl, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain hfA hfB) hfC
    dsimp only [bPart4]; simpa [mA, mB, mC, accB, accA, List.append_assoc] using hall
  · unfold pureConcCore mPolyCore mpPolyCore
    simp only [h154, h153, h152, h151, h150, h149, h148, h147, h146, h145, h144, h143, h142, h141,
      h140,
      h139, h138, h137, h136, h135, h134, h133, h132, h131, h130, h129, h128, h127, h126, h125,
        h124,
      h123, h122, h121, h120, h119, h118, h117, h116, h115, h114, h113, h112, h111, h110, h109,
        h108,
      h107, h106, h105, h104, h103, h102, h101, h100, h99, h98, h97, h96, h95, h94, h93, h92, h91,
      A1, A2, A3, D, InvD, D41, D42, D43, x4s, y4s]

private theorem fold_simplex_final_block
    (accD acc91 : List ((Fin 6 → ℝ) → ℝ)) (hinv : SimplexPreInv acc91)
    (hlD : accD.length = 178)
    (go91D : ∀ m idx, idx < 91 → idxGetG (m ++ accD) idx = idxGetG acc91 idx)
    (A1 A2 A3 D41 D42 D43 InvD f44_45 n158 n159 n160 n164 n177 : (Fin 6 → ℝ) → ℝ)
    (ha1 : idxGetG acc91 29 = some A1) (ha2 : idxGetG acc91 31 = some A2)
    (ha3 : idxGetG acc91 33 = some A3) (hd41 : idxGetG acc91 63 = some D41)
    (hd42 : idxGetG acc91 72 = some D42) (hd43 : idxGetG acc91 81 = some D43)
    (hInvD : idxGetG acc91 49 = some InvD)
    (g154D : ∀ m, idxGetG (m ++ accD) 154 = some f44_45)
    (g158D : ∀ m, idxGetG (m ++ accD) 158 = some n158)
    (g159D : ∀ m, idxGetG (m ++ accD) 159 = some n159)
    (g160D : ∀ m, idxGetG (m ++ accD) 160 = some n160)
    (g164D : ∀ m, idxGetG (m ++ accD) 164 = some n164)
    (g177D : ∀ m, idxGetG (m ++ accD) 177 = some n177)
    (n178 n179 n180 n181 n182 n183 n184 n185 n186 n187 n188 n189 n190 : (Fin 6 → ℝ) → ℝ)
    (n191 n192 n193 n194 n195 n196 n197 n198 n199 n200 n201 n202 : (Fin 6 → ℝ) → ℝ)
    (h178 : n178 = fun x => n164 x * n159 x)
    (h179 : n179 = fun x => rho (x 2) * x 0)
    (h180 : n180 = fun x => A1 x * A2 x)
    (h181 : n181 = fun x => n180 x + D43 x)
    (h182 : n182 = fun x => n179 x * n181 x)
    (h183 : n183 = fun x => n178 x - n182 x)
    (h184 : n184 = fun x => rho (x 0) * x 2)
    (h185 : n185 = fun x => A3 x * A2 x)
    (h186 : n186 = fun x => n185 x + D41 x)
    (h187 : n187 = fun x => n184 x * n186 x)
    (h188 : n188 = fun x => n183 x - n187 x)
    (h189 : n189 = fun x => 2 * n159 x)
    (h190 : n190 = fun x => n189 x * n160 x)
    (h191 : n191 = fun x => D42 x * InvD x)
    (h192 : n192 = fun x => n190 x + n191 x)
    (h193 : n193 = fun x => (x 4 * x 4) * n192 x)
    (h194 : n194 = fun x => n193 x - 1)
    (h195 : n195 = fun x => n177 x * n194 x)
    (h196 : n196 = fun x => 2 * (x 4 * x 4))
    (h197 : n197 = fun x => n196 x * n188 x)
    (h198 : n198 = fun x => n195 x - n197 x)
    (h199 : n199 = fun x => x 0 * n158 x)
    (h200 : n200 = fun x => (n199 x)⁻¹)
    (h201 : n201 = fun x => n198 x * n200 x)
    (h202 : n202 = fun x => f44_45 x + n201 x) :
    FoldI evalLpFunI
      [mk2 4 164 159, mk2 4 90 0, mk2 4 29 31, mk2 2 180 81, mk2 4 179 181, mk2 3 178 182,
       mk2 4 84 2, mk2 4 33 31, mk2 2 185 63, mk2 4 184 186, mk2 3 183 187,
       mk2 4 14 159, mk2 4 189 160, mk2 4 72 49, mk2 2 190 191, mk2 4 10 192, mk2 3 193 13,
       mk2 4 177 194, mk2 4 14 10, mk2 4 196 188, mk2 3 195 197, mk2 4 0 158, mk2 5 199 0,
       mk2 4 198 200, mk2 2 154 201] accD = some
        (n202 :: [n201, n200, n199, n198, n197, n196, n195, n194, n193, n192, n191,
      n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180,
      n179, n178] ++ accD) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
      rfl))))))))))))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show accD = [] ++ accD from rfl, g164D [], g159D
    [], h178]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 90 (by omega), hinv.he3, go91D _ 0 (by
    omega), hy_at hinv.toLpPreludeInv 0 0, h179]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 29 (by omega), ha1, go91D _ 31 (by
    omega), ha2, h180]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (180:Nat) = 178 + [n179, n178].length from
    rfl, lp_hd accD hlD n180 _, go91D _ 81 (by omega), hd43, h181]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (179:Nat) = 178 + [n178].length from rfl,
    lp_st accD hlD n179 [n181, n180] _, show (181:Nat) = 178 + [n180, n179, n178].length from rfl,
    lp_hd accD hlD n181 _, h182]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (178:Nat) = 178 + [].length from rfl, lp_st
    accD hlD n178 [n182, n181, n180, n179] [], show (182:Nat) = 178 + [n181, n180, n179,
    n178].length from rfl, lp_hd accD hlD n182 _, h183]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 84 (by omega), hinv.he1, go91D _ 2 (by
    omega), hy_at hinv.toLpPreludeInv 2 2, h184]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 33 (by omega), ha3, go91D _ 31 (by
    omega), ha2, h185]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (185:Nat) = 178 + [n184, n183, n182, n181,
    n180, n179, n178].length from rfl, lp_hd accD hlD n185 _, go91D _ 63 (by omega), hd41,
    h186]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (184:Nat) = 178 + [n183, n182, n181, n180,
    n179, n178].length from rfl, lp_st accD hlD n184 [n186, n185] _, show (186:Nat) = 178 + [n185,
    n184, n183, n182, n181, n180, n179, n178].length from rfl, lp_hd accD hlD n186 _, h187]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (183:Nat) = 178 + [n182, n181, n180, n179,
    n178].length from rfl, lp_st accD hlD n183 [n187, n186, n185, n184] _, show (187:Nat) = 178 +
    [n186, n185, n184, n183, n182, n181, n180, n179, n178].length from rfl, lp_hd accD hlD n187 _,
    h188]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 14 (by omega), hinv.hc2, g159D _, h189]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (189:Nat) = 178 + [n188, n187, n186, n185,
    n184, n183, n182, n181, n180, n179, n178].length from rfl, lp_hd accD hlD n189 _, g160D _,
    h190]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 72 (by omega), hd42, go91D _ 49 (by
    omega), hInvD, h191]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (190:Nat) = 178 + [n189, n188, n187, n186,
    n185, n184, n183, n182, n181, n180, n179, n178].length from rfl, lp_st accD hlD n190 [n191] _,
    show (191:Nat) = 178 + [n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180,
    n179, n178].length from rfl, lp_hd accD hlD n191 _, h192]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 10 (by omega), hx_at hinv.toLpPreludeInv 4
    10, show (192:Nat) = 178 + [n191, n190, n189, n188, n187, n186, n185, n184, n183, n182, n181,
    n180, n179, n178].length from rfl, lp_hd accD hlD n192 _, h193]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (193:Nat) = 178 + [n192, n191, n190, n189,
    n188, n187, n186, n185, n184, n183, n182, n181, n180, n179, n178].length from rfl, lp_hd accD
    hlD n193 _, go91D _ 13 (by omega), hinv.hc1, h194]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [g177D _, show (194:Nat) = 178 + [n193, n192, n191,
    n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180, n179, n178].length from rfl,
    lp_hd accD hlD n194 _, h195]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 14 (by omega), hinv.hc2, go91D _ 10 (by
    omega), hx_at hinv.toLpPreludeInv 4 10, h196]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (196:Nat) = 178 + [n195, n194, n193, n192,
    n191, n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180, n179, n178].length
    from rfl, lp_hd accD hlD n196 _, show (188:Nat) = 178 + [n187, n186, n185, n184, n183, n182,
    n181, n180, n179, n178].length from rfl, lp_st accD hlD n188 [n196, n195, n194, n193, n192,
    n191, n190, n189] _, h197]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (195:Nat) = 178 + [n194, n193, n192, n191,
    n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180, n179, n178].length from rfl,
    lp_st accD hlD n195 [n197, n196] _, show (197:Nat) = 178 + [n196, n195, n194, n193, n192,
    n191, n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180, n179, n178].length
    from rfl, lp_hd accD hlD n197 _, h198]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91D _ 0 (by omega), hy_at hinv.toLpPreludeInv 0
    0, g158D _, h199]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (199:Nat) = 178 + [n198, n197, n196, n195,
    n194, n193, n192, n191, n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180,
    n179, n178].length from rfl, lp_hd accD hlD n199 _, h200]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (198:Nat) = 178 + [n197, n196, n195, n194,
    n193, n192, n191, n190, n189, n188, n187, n186, n185, n184, n183, n182, n181, n180, n179,
    n178].length from rfl, lp_st accD hlD n198 [n200, n199] _, show (200:Nat) = 178 + [n199, n198,
    n197, n196, n195, n194, n193, n192, n191, n190, n189, n188, n187, n186, n185, n184, n183,
    n182, n181, n180, n179, n178].length from rfl, lp_hd accD hlD n200 _, h201]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [g154D _, show (201:Nat) = 178 + [n200, n199, n198,
    n197, n196, n195, n194, n193, n192, n191, n190, n189, n188, n187, n186, n185, n184, n183,
    n182, n181, n180, n179, n178].length from rfl, lp_hd accD hlD n201 _, h202]

private theorem fold_simplex_block_155
    (acc acc91 : List ((Fin 6 → ℝ) → ℝ))
    (hinv : SimplexPreInv acc91) (hl : acc.length = 155)
    (go91 : ∀ m idx, idx < 91 → idxGetG (m ++ acc) idx = idxGetG acc91 idx)
    (A1 A2 A3 D41 D43 : (Fin 6 → ℝ) → ℝ)
    (ha1 : idxGetG acc91 29 = some A1)
    (ha2 : idxGetG acc91 31 = some A2)
    (ha3 : idxGetG acc91 33 = some A3)
    (hd41 : idxGetG acc91 63 = some D41)
    (hd43 : idxGetG acc91 81 = some D43)
    (n155 n156 n157 n158 n159 n160 n161 n162 n163 n164 n165 n166 : (Fin 6 → ℝ) → ℝ)
    (n167 n168 n169 n170 n171 n172 n173 n174 n175 n176 n177 : (Fin 6 → ℝ) → ℝ)
    (h155 : n155 = fun x : Fin 6 → ℝ => (x 2 * x 2) * (x 0 * x 0))
    (h156 : n156 = fun x => 4 * n155 x)
    (h157 : n157 = fun x => A2 x * A2 x)
    (h158 : n158 = fun x => n156 x - n157 x)
    (h159 : n159 = fun x => 2 * A2 x)
    (h160 : n160 = fun x => (n158 x)⁻¹)
    (h161 : n161 = fun x : Fin 6 → ℝ => x 2 * x 0)
    (h162 : n162 = fun x => x 1 * n161 x)
    (h163 : n163 = fun x => rho (x 1) * n162 x)
    (h164 : n164 = fun x => 2 * n163 x)
    (h165 : n165 = fun x => n164 x * n158 x)
    (h166 : n166 = fun x => rho (x 2) * x 0)
    (h167 : n167 = fun x => D43 x * A2 x)
    (h168 : n168 = fun x => A1 x * n158 x)
    (h169 : n169 = fun x => n167 x - n168 x)
    (h170 : n170 = fun x => n166 x * n169 x)
    (h171 : n171 = fun x => rho (x 0) * x 2)
    (h172 : n172 = fun x => D41 x * A2 x)
    (h173 : n173 = fun x => A3 x * n158 x)
    (h174 : n174 = fun x => n172 x - n173 x)
    (h175 : n175 = fun x => n171 x * n174 x)
    (h176 : n176 = fun x => n170 x + n175 x)
    (h177 : n177 = fun x => n165 x + n176 x) :
    FoldI evalLpFunI
      [mk2 4 8 6, mk2 4 16 155, mk2 4 31 31, mk2 3 156 157, mk2 4 14 31, mk2 5 158 0,
       mk2 4 2 0, mk2 4 1 161, mk2 4 87 162, mk2 4 14 163, mk2 4 164 158, mk2 4 90 0,
       mk2 4 81 31, mk2 4 29 158, mk2 3 167 168, mk2 4 166 169, mk2 4 84 2, mk2 4 63 31,
       mk2 4 33 158, mk2 3 172 173, mk2 4 171 174, mk2 2 170 175, mk2 2 165 176] acc = some (
        [n177, n176, n175, n174, n173, n172, n171, n170, n169, n168, n167, n166,
        n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155] ++ acc) := by
  refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
    ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_
    (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl))))))))))))))))))))))
  · simp only [evalLpFunI, evalLpFun, mk2]
    rw [show acc = [] ++ acc from rfl, go91 [] 8 (by omega), hx_at hinv.toLpPreludeInv 2 8,
      go91 [] 6 (by omega), hx_at hinv.toLpPreludeInv 0 6, h155]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 16 (by omega), hinv.hc4, show (155:Nat) =
    155 + [].length from rfl, lp_hd acc hl n155 [], h156]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 31 (by omega), ha2, h157]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (156:Nat) = 155 + [n155].length from rfl,
    lp_st acc hl n156 [n157] _, show (157:Nat) = 155 + [n156, n155].length from rfl, lp_hd acc hl
    n157 _, h158]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 14 (by omega), hinv.hc2, go91 _ 31 (by
    omega), ha2, h159]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (158:Nat) = 155 + [n157, n156, n155].length
    from rfl, lp_st acc hl n158 [n159] _, h160]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 2 (by omega), hy_at hinv.toLpPreludeInv 2
    2, go91 _ 0 (by omega), hy_at hinv.toLpPreludeInv 0 0, h161]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 1 (by omega), hy_at hinv.toLpPreludeInv 1
    1, show (161:Nat) = 155 + [n160, n159, n158, n157, n156, n155].length from rfl, lp_hd acc hl
    n161 _, h162]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 87 (by omega), hinv.he2, show (162:Nat) =
    155 + [n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_hd acc hl n162 _, h163]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 14 (by omega), hinv.hc2, show (163:Nat) =
    155 + [n162, n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_hd acc hl n163 _,
    h164]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (164:Nat) = 155 + [n163, n162, n161, n160,
    n159, n158, n157, n156, n155].length from rfl, lp_hd acc hl n164 _, show (158:Nat) = 155 +
    [n157, n156, n155].length from rfl, lp_st acc hl n158 [n164, n163, n162, n161, n160, n159] _,
    h165]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 90 (by omega), hinv.he3, go91 _ 0 (by
    omega), hy_at hinv.toLpPreludeInv 0 0, h166]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 81 (by omega), hd43, go91 _ 31 (by
    omega), ha2, h167]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 29 (by omega), ha1, show (158:Nat) =
    155 + [n157, n156, n155].length from rfl, lp_st acc hl n158 [n167, n166, n165, n164, n163,
    n162, n161, n160, n159] _, h168]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (167:Nat) = 155 + [n166, n165, n164, n163,
    n162, n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_st acc hl n167 [n168] _,
    show (168:Nat) = 155 + [n167, n166, n165, n164, n163, n162, n161, n160, n159, n158, n157,
    n156, n155].length from rfl, lp_hd acc hl n168 _, h169]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (166:Nat) = 155 + [n165, n164, n163, n162,
    n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_st acc hl n166 [n169, n168,
    n167] _, show (169:Nat) = 155 + [n168, n167, n166, n165, n164, n163, n162, n161, n160, n159,
    n158, n157, n156, n155].length from rfl, lp_hd acc hl n169 _, h170]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 84 (by omega), hinv.he1, go91 _ 2 (by
    omega), hy_at hinv.toLpPreludeInv 2 2, h171]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 63 (by omega), hd41, go91 _ 31 (by
    omega), ha2, h172]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [go91 _ 33 (by omega), ha3, show (158:Nat) =
    155 + [n157, n156, n155].length from rfl, lp_st acc hl n158 [n172, n171, n170, n169, n168,
    n167, n166, n165, n164, n163, n162, n161, n160, n159] _, h173]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (172:Nat) = 155 + [n171, n170, n169, n168,
    n167, n166, n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155].length from rfl,
    lp_st acc hl n172 [n173] _, show (173:Nat) = 155 + [n172, n171, n170, n169, n168, n167, n166,
    n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_hd acc
    hl n173 _, h174]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (171:Nat) = 155 + [n170, n169, n168, n167,
    n166, n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_st
    acc hl n171 [n174, n173, n172] _, show (174:Nat) = 155 + [n173, n172, n171, n170, n169, n168,
    n167, n166, n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155].length from rfl,
    lp_hd acc hl n174 _, h175]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (170:Nat) = 155 + [n169, n168, n167, n166,
    n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155].length from rfl, lp_st acc
    hl n170 [n175, n174, n173, n172, n171] _, show (175:Nat) = 155 + [n174, n173, n172, n171,
    n170, n169, n168, n167, n166, n165, n164, n163, n162, n161, n160, n159, n158, n157, n156,
    n155].length from rfl, lp_hd acc hl n175 _, h176]
  · simp only [evalLpFunI, evalLpFun, mk2]; rw [show (165:Nat) = 155 + [n164, n163, n162, n161,
    n160, n159, n158, n157, n156, n155].length from rfl, lp_st acc hl n165 [n176, n175, n174,
    n173, n172, n171, n170, n169, n168, n167, n166] _, show (176:Nat) = 155 + [n175, n174, n173,
    n172, n171, n170, n169, n168, n167, n166, n165, n164, n163, n162, n161, n160, n159, n158,
    n157, n156, n155].length from rfl, lp_hd acc hl n176 _, h177]

private theorem fold_simplex_part5 (acc : List ((Fin 6 → ℝ) → ℝ)) (acc91 : List ((Fin 6 → ℝ) → ℝ))
    (f44_45 : (Fin 6 → ℝ) → ℝ) (hinv : SimplexPreInv acc91) (hl : acc.length = 155)
    (hsuf : ∀ idx, idx < 91 → idxGetG acc idx = idxGetG acc91 idx)
    (hg154 : idxGetG acc 154 = some f44_45) :
    let bPart5 : List (OxI.NNode 6) := [
      mk2 4 8 6, mk2 4 16 155, mk2 4 31 31, mk2 3 156 157, mk2 4 14 31, mk2 5 158 0,
      mk2 4 2 0, mk2 4 1 161, mk2 4 87 162, mk2 4 14 163, mk2 4 164 158, mk2 4 90 0,
      mk2 4 81 31, mk2 4 29 158, mk2 3 167 168, mk2 4 166 169, mk2 4 84 2, mk2 4 63 31,
      mk2 4 33 158, mk2 3 172 173, mk2 4 171 174, mk2 2 170 175, mk2 2 165 176,
      mk2 4 164 159, mk2 4 90 0, mk2 4 29 31, mk2 2 180 81, mk2 4 179 181, mk2 3 178 182,
      mk2 4 84 2, mk2 4 33 31, mk2 2 185 63, mk2 4 184 186, mk2 3 183 187,
      mk2 4 14 159, mk2 4 189 160, mk2 4 72 49, mk2 2 190 191, mk2 4 10 192, mk2 3 193 13,
      mk2 4 177 194, mk2 4 14 10, mk2 4 196 188, mk2 3 195 197, mk2 4 0 158, mk2 5 199 0,
      mk2 4 198 200, mk2 2 154 201]
    ∃ ff fs, FoldI evalLpFunI bPart5 acc = some (ff :: fs) ∧
      (∀ x,
        let y1 := x 0; let y2 := x 1; let y3 := x 2
        let y4 := 25 / 4 - x 4 - x 5; let y5 := x 4; let y6 := x 5
        let x1 := y1 * y1; let x3 := y3 * y3; let x5 := y5 * y5
        let u5 := 4 * (x3 * x1) - (x1 + x3 - x5) * (x1 + x3 - x5)
        ff x = f44_45 x + pureConcCore y2 y3 y1 y5 y6 y4 * (y1 * u5)⁻¹) := by
  intro bPart5
  set y4s : (Fin 6 → ℝ) → ℝ := fun x => 25 / 4 - x 4 - x 5
  set x4s : (Fin 6 → ℝ) → ℝ := fun x => y4s x * y4s x
  set A1 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1 + x 2 * x 2 - x4s x
  set A2 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 2 * x 2 - x 4 * x 4
  set A3 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1 - x 5 * x 5
  set D : (Fin 6 → ℝ) → ℝ := fun x => deltaY (x 0) (x 1) (x 2) (y4s x) (x 4) (x 5)
  set InvD : (Fin 6 → ℝ) → ℝ := fun x => (D x)⁻¹
  set D41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x4s x) (x 4 * x
    4) (x 5 * x 5)
  set D42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5
    * x 5) (x4s x)
  set D43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x4s
    x) (x 4 * x 4)
  have go91 : ∀ m idx, idx < 91 → idxGetG (m ++ acc) idx = idxGetG acc91 idx := fun m idx h => by
    rw [idxGetG_append m acc idx (by omega), hsuf idx h]
    -- Chunk D: nodes 155..177 (23 nodes -> u5=158, up5=159, inv_u5=160, c1_5=164, M5=177)
  obtain ⟨n155, h155⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 2 * x 2) * (x 0 * x 0))
  obtain ⟨n156, h156⟩ := opaque_fn (fun x => 4 * n155 x)
  obtain ⟨n157, h157⟩ := opaque_fn (fun x => A2 x * A2 x)
  obtain ⟨n158, h158⟩ := opaque_fn (fun x => n156 x - n157 x)
  obtain ⟨n159, h159⟩ := opaque_fn (fun x => 2 * A2 x)
  obtain ⟨n160, h160⟩ := opaque_fn (fun x => (n158 x)⁻¹)
  obtain ⟨n161, h161⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 2 * x 0)
  obtain ⟨n162, h162⟩ := opaque_fn (fun x => x 1 * n161 x)
  obtain ⟨n163, h163⟩ := opaque_fn (fun x => rho (x 1) * n162 x)
  obtain ⟨n164, h164⟩ := opaque_fn (fun x => 2 * n163 x)
  obtain ⟨n165, h165⟩ := opaque_fn (fun x => n164 x * n158 x)
  obtain ⟨n166, h166⟩ := opaque_fn (fun x => rho (x 2) * x 0)
  obtain ⟨n167, h167⟩ := opaque_fn (fun x => D43 x * A2 x)
  obtain ⟨n168, h168⟩ := opaque_fn (fun x => A1 x * n158 x)
  obtain ⟨n169, h169⟩ := opaque_fn (fun x => n167 x - n168 x)
  obtain ⟨n170, h170⟩ := opaque_fn (fun x => n166 x * n169 x)
  obtain ⟨n171, h171⟩ := opaque_fn (fun x => rho (x 0) * x 2)
  obtain ⟨n172, h172⟩ := opaque_fn (fun x => D41 x * A2 x)
  obtain ⟨n173, h173⟩ := opaque_fn (fun x => A3 x * n158 x)
  obtain ⟨n174, h174⟩ := opaque_fn (fun x => n172 x - n173 x)
  obtain ⟨n175, h175⟩ := opaque_fn (fun x => n171 x * n174 x)
  obtain ⟨n176, h176⟩ := opaque_fn (fun x => n170 x + n175 x)
  obtain ⟨n177, h177⟩ := opaque_fn (fun x => n165 x + n176 x)
  set mD := [n177, n176, n175, n174, n173, n172, n171, n170, n169, n168, n167, n166, n165, n164,
    n163, n162, n161, n160, n159, n158, n157, n156, n155]
  have hfD := fold_simplex_block_155 acc acc91 hinv hl go91
    A1 A2 A3 D41 D43
    hinv.ha1 hinv.ha2 hinv.ha3 hinv.hd41 hinv.hd43
    n155 n156 n157 n158 n159 n160 n161 n162 n163 n164 n165 n166
    n167 n168 n169 n170 n171 n172 n173 n174 n175 n176 n177
    h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168
    h169 h170 h171 h172 h173 h174 h175 h176 h177
  set accD := mD ++ acc
  have hlD : accD.length = 178 := by simp [accD, mD, hl]
  have go91D : ∀ m idx, idx < 91 → idxGetG (m ++ accD) idx = idxGetG acc91 idx := fun m idx h => by
    rw [show m ++ accD = (m ++ mD) ++ acc by simp [accD, List.append_assoc]]; exact go91 _ idx h
  have g154D : ∀ m, idxGetG (m ++ accD) 154 = some f44_45 := fun m => by
    rw [show m ++ accD = (m ++
      mD) ++ acc by simp [accD, List.append_assoc], idxGetG_append _ acc 154 (by omega), hg154]
  have g158D : ∀ m, idxGetG (m ++ accD) 158 = some n158 := fun m => by
    rw [idxGetG_append m accD 158
      (by omega), show (158:Nat) = 155 + [n157, n156, n155].length from rfl]
    exact lp_st acc hl n158
      [n177, n176, n175, n174, n173, n172, n171, n170, n169, n168, n167, n166, n165, n164,
        n163, n162,
      n161, n160, n159] _
  have g159D : ∀ m, idxGetG (m ++ accD) 159 = some n159 := fun m => by
    rw [idxGetG_append m accD 159
      (by omega), show (159:Nat) = 155 + [n158, n157, n156, n155].length from rfl]
    exact lp_st acc hl
      n159 [n177, n176, n175, n174, n173, n172, n171, n170, n169, n168, n167, n166, n165, n164,
        n163,
      n162, n161, n160] _
  have g160D : ∀ m, idxGetG (m ++ accD) 160 = some n160 := fun m => by
    rw [idxGetG_append m accD 160
      (by omega), show (160:Nat) = 155 + [n159, n158, n157, n156, n155].length from rfl]
    exact lp_st
      acc hl n160 [n177, n176, n175, n174, n173, n172, n171, n170, n169, n168, n167, n166,
        n165, n164,
      n163, n162, n161] _
  have g164D : ∀ m, idxGetG (m ++ accD) 164 = some n164 := fun m => by
    rw [idxGetG_append m accD 164
      (by omega), show (164:Nat) = 155 + [n163, n162, n161, n160, n159, n158, n157, n156,
        n155].length
      from rfl]
    exact lp_st acc hl n164 [n177, n176, n175, n174, n173, n172, n171, n170, n169, n168,
      n167, n166, n165] _
  have g177D : ∀ m, idxGetG (m ++ accD) 177 = some n177 := fun m => by
    rw [idxGetG_append m accD 177
      (by omega), show (177:Nat) = 155 + [n176, n175, n174, n173, n172, n171, n170, n169, n168,
        n167,
      n166, n165, n164, n163, n162, n161, n160, n159, n158, n157, n156, n155].length from rfl]
    exact
      lp_hd acc hl n177 _
  -- Chunk E: nodes 178..202 (25 nodes -> Mp5=188, t55=201, root=202)
  obtain ⟨n178, h178⟩ := opaque_fn (fun x => n164 x * n159 x)
  obtain ⟨n179, h179⟩ := opaque_fn (fun x => rho (x 2) * x 0)
  obtain ⟨n180, h180⟩ := opaque_fn (fun x => A1 x * A2 x)
  obtain ⟨n181, h181⟩ := opaque_fn (fun x => n180 x + D43 x)
  obtain ⟨n182, h182⟩ := opaque_fn (fun x => n179 x * n181 x)
  obtain ⟨n183, h183⟩ := opaque_fn (fun x => n178 x - n182 x)
  obtain ⟨n184, h184⟩ := opaque_fn (fun x => rho (x 0) * x 2)
  obtain ⟨n185, h185⟩ := opaque_fn (fun x => A3 x * A2 x)
  obtain ⟨n186, h186⟩ := opaque_fn (fun x => n185 x + D41 x)
  obtain ⟨n187, h187⟩ := opaque_fn (fun x => n184 x * n186 x)
  obtain ⟨n188, h188⟩ := opaque_fn (fun x => n183 x - n187 x)
  obtain ⟨n189, h189⟩ := opaque_fn (fun x => 2 * n159 x)
  obtain ⟨n190, h190⟩ := opaque_fn (fun x => n189 x * n160 x)
  obtain ⟨n191, h191⟩ := opaque_fn (fun x => D42 x * InvD x)
  obtain ⟨n192, h192⟩ := opaque_fn (fun x => n190 x + n191 x)
  obtain ⟨n193, h193⟩ := opaque_fn (fun x => (x 4 * x 4) * n192 x)
  obtain ⟨n194, h194⟩ := opaque_fn (fun x => n193 x - 1)
  obtain ⟨n195, h195⟩ := opaque_fn (fun x => n177 x * n194 x)
  obtain ⟨n196, h196⟩ := opaque_fn (fun x => 2 * (x 4 * x 4))
  obtain ⟨n197, h197⟩ := opaque_fn (fun x => n196 x * n188 x)
  obtain ⟨n198, h198⟩ := opaque_fn (fun x => n195 x - n197 x)
  obtain ⟨n199, h199⟩ := opaque_fn (fun x => x 0 * n158 x)
  obtain ⟨n200, h200⟩ := opaque_fn (fun x => (n199 x)⁻¹)
  obtain ⟨n201, h201⟩ := opaque_fn (fun x => n198 x * n200 x)
  obtain ⟨n202, h202⟩ := opaque_fn (fun x => f44_45 x + n201 x)
  set mE := [n201, n200, n199, n198, n197, n196, n195, n194, n193, n192, n191, n190, n189, n188,
    n187, n186, n185, n184, n183, n182, n181, n180, n179, n178]
  have hfE := fold_simplex_final_block accD acc91 hinv hlD go91D
    A1 A2 A3 D41 D42 D43 InvD f44_45 n158 n159 n160 n164 n177
    hinv.ha1 hinv.ha2 hinv.ha3 hinv.hd41 hinv.hd42 hinv.hd43 hinv.hInvD
    g154D g158D g159D g160D g164D g177D
    n178 n179 n180 n181 n182 n183 n184 n185 n186 n187 n188 n189 n190
    n191 n192 n193 n194 n195 n196 n197 n198 n199 n200 n201 n202
    h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191
    h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202
  refine ⟨n202, mE ++ accD, ?_, fun x => ?_⟩
  · have hall := fold_append_chain hfD hfE
    dsimp only [bPart5]; simpa [mE, mD, accD, List.append_assoc] using hall
  · have hDsym : deltaY (x 1) (x 2) (x 0) (x 4) (x 5) (y4s x) = D x := by
      unfold D deltaY deltaX; ring
    have ha2c : x 2 * x 2 + x 0 * x 0 - x 4 * x 4 = A2 x := by simp only [A2]; ring
    have ha3c : x 1 * x 1 + x 0 * x 0 - x 5 * x 5 = A3 x := by simp only [A3]; ring
    have ha1c : x 1 * x 1 + x 2 * x 2 - x4s x = A1 x := rfl
    unfold pureConcCore mPolyCore mpPolyCore
    simp only [h202, h201, h200, h199, h198, h197, h196, h195, h194, h193, h192, h191, h190, h189,
      h188,
      h187, h186, h185, h184, h183, h182, h181, h180, h179, h178, h177, h176, h175, h174, h173,
        h172,
      h171, h170, h169, h168, h167, h166, h165, h164, h163, h162, h161, h160, h159, h158, h157,
        h156, h155,
      hDsym, ha2c, ha3c, A1, A2, A3, D, InvD, D41, D42, D43, x4s, y4s]

theorem fold_mkSimplexConcNodes :
    ∃ ff fs, FoldI evalLpFunI mkSimplexConcNodes [] = some (ff :: fs) ∧
      (∀ x, ff x = simplexConcTarget x) := by
  obtain ⟨acc91, hf91, hinv91⟩ := fold_simplex_prefix
  obtain ⟨f44_45, m4, hf4, hl4, hf4_eq⟩ := fold_simplex_part4 acc91 hinv91
  set acc155 := (f44_45 :: m4) ++ acc91
  have hl155 : acc155.length = 155 := by simp [acc155, hl4, hinv91.hlen91]
  have hsuf : ∀ idx, idx < 91 → idxGetG acc155 idx = idxGetG acc91 idx := fun idx h =>
    idxGetG_append (f44_45 :: m4) acc91 idx (by rw [hinv91.hlen91]; exact h)
  have hg154 : idxGetG acc155 154 = some f44_45 := by
    rw [show (154:Nat) = acc91.length + m4.length from by simp [hinv91.hlen91, hl4]]; exact
      get_head_lp f44_45 m4 acc91
  obtain ⟨ff, fs, hf5, hff⟩ := fold_simplex_part5 acc155 acc91 f44_45 hinv91 hl155 hsuf hg154
  refine ⟨ff, fs, ?_, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain hf91 hf4) hf5
    unfold mkSimplexConcNodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hff x, hf4_eq x]; rfl

theorem simplexConc_pos_of_treeL2Plus
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkSimplexConcAdapter] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < simplexConcTarget x := by
  refine checkLpTreeL2Plus_single_sound mkSimplexConcAdapter _ guard root ?_ ?_ symPairs tree hchk
  · intro _ _ nd h; unfold mkSimplexConcAdapter mkSimplexConcNodes at h; dsimp only at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkSimplexConcNodes
    exact ⟨ff, fs, hf, fun x _ => hff x⟩


end Kepler.Nli.Engines.LpCompact
