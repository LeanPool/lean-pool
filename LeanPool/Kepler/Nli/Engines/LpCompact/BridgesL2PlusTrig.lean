/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesFold

/-!
# LpCompact L2+ Trig DAG Bridges & Existing Adapter L2+ Wrappers

Modular sub-module of `BridgesL2Plus`: `mkRhazimCosNodes`, `mkSolTanNodes`,
and L2+ tree wrappers for `cosElim`, `cleanDeriv`, `dirtyDeriv`, `eulerTaum`.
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

/-! ## 5. Compositional Folds & `*_pos_of_treeL2Plus` for ALL 8 New L2+ DAG Builders -/

/-! ### L2+ DAG 1: `mkRhazimCosNodes` -/

/-- Azimuth score target after replacing the cosine term by its certified polynomial bound. -/
noncomputable def rhazimCosTarget (rhSlot : Fin 3) (negSign : Bool) (Lc0 : ℝ) (Ly : Fin 6 → ℝ)
    (rem : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let L := Lc0 + ∑ i : Fin 6, x i * Ly i
  match rhSlot.val with
  | 0 =>
    let t := L * (rho (x 0))⁻¹ - Real.pi / 2
    let c := if negSign then negSinPoly11 t + rem else negSinPoly11 t - rem
    let su := Real.sqrt (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) *
              Real.sqrt (upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    let d4 := deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
    if negSign then d4 - c * su else c * su - d4
  | 1 =>
    let t := L * (rho (x 1))⁻¹ - Real.pi / 2
    let c := if negSign then negSinPoly11 t + rem else negSinPoly11 t - rem
    let su := Real.sqrt (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) *
              Real.sqrt (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    let d4 := deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
    if negSign then d4 - c * su else c * su - d4
  | _ =>
    let t := L * (rho (x 2))⁻¹ - Real.pi / 2
    let c := if negSign then negSinPoly11 t + rem else negSinPoly11 t - rem
    let su := Real.sqrt (upsX (x 2 * x 2) (x 0 * x 0) (x 4 * x 4)) *
              Real.sqrt (upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3))
    let d4 := deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)
    if negSign then d4 - c * su else c * su - d4

/-- The five nodes which add up the squared edge lengths, folded on top of a stack that satisfies
the prelude invariant. -/
private theorem fold_sumXBlock (accSu : List ((Fin 6 → ℝ) → ℝ)) (hinvSu : LpPreludeInv accSu)
    (b4 : ℕ) (hlSu : accSu.length = b4) :
    let s0f : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
    let s1f : (Fin 6 → ℝ) → ℝ := fun x => s0f x + x 2 * x 2
    let s2f : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3 + x 4 * x 4
    let s3f : (Fin 6 → ℝ) → ℝ := fun x => s2f x + x 5 * x 5
    FoldI evalLpFunI [mk2 2 6 7, mk2 2 b4 8, mk2 2 9 10, mk2 2 (b4+2) 11, mk2 2 (b4+1) (b4+3)]
      accSu = some ([sumX, s3f, s2f, s1f, s0f] ++ accSu) := by
  intro s0f s1f s2f s3f
  have hs4_eq : (fun x => s1f x + s3f x) = sumX := by
    funext x
    unfold sumX
    simp only [s3f, s2f, s1f, s0f]
    ring
  have h24 : 24 ≤ accSu.length := hinvSu.hlen
  have k0 : evalLpFunI accSu (mk2 2 6 7) = some s0f := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hx_at hinvSu 0 6, hx_at hinvSu 1 7]
  have k1 : evalLpFunI ([s0f] ++ accSu) (mk2 2 b4 8) = some s1f := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4 = accSu.length + [].length from by simp
      [hlSu], get_head_lp s0f [] accSu, idxGetG_append _ accSu 8 (by omega), hx_at hinvSu 2
      8]
  have k2 : evalLpFunI ([s1f, s0f] ++ accSu) (mk2 2 9 10) = some s2f := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append _ accSu 9 (by omega), hx_at
      hinvSu 3 9, idxGetG_append _ accSu 10 (by omega), hx_at hinvSu 4 10]
  have k3 : evalLpFunI ([s2f, s1f, s0f] ++ accSu) (mk2 2 (b4+2) 11) = some s3f := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+2 = accSu.length + [s1f, s0f].length
      from by simp [hlSu], get_head_lp s2f _ accSu, idxGetG_append _ accSu 11 (by omega),
      hx_at hinvSu 5 11]
  have k4 : evalLpFunI ([s3f, s2f, s1f, s0f] ++ accSu) (mk2 2 (b4+1) (b4+3)) = some sumX := by
    rw [← hs4_eq]; simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b4+1 = accSu.length + [s0f].length from by simp [hlSu], get_in_m_lp [s3f, s2f]
      [s0f] accSu s1f,
        show b4+3 = accSu.length + [s2f, s1f, s0f].length from by simp [hlSu], get_head_lp
          s3f _ accSu]
  exact fold_cons_eq k0 (fold_cons_eq k1 (fold_cons_eq k2 (fold_cons_eq k3 (fold_cons_eq k4
    rfl))))

private theorem fold_rhazim_cos_tail (negSign : Bool)
    (remQ u0 u1 u2 u3 v0 v1 v2 v3 : OxI.QR)
    (accL : List ((Fin 6 → ℝ) → ℝ)) (b0 idxL : Nat) (fL : (Fin 6 → ℝ) → ℝ)
    (hlL_eq : accL.length = b0) (hinvL : LpPreludeInv accL)
    (hgetL : idxGetG accL idxL = some fL) (hidxL : idxL < b0) :
    ∀ (i1 i2 i3 i4 i5 i6 : Fin 6),
    (∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 + x i6 *
      x i6 = sumX x) →
    let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
    let x4 := 6 + i4.val; let x5 := 6 + i5.val; let x6 := 6 + i6.val
    let bRho := rhoBlock i1.val b0
    let bT : List (OxI.NNode 6) := [mk2 5 (b0+2) 0, mk2 4 idxL (b0+3), mk2 3 (b0+4) 17]
    let b1 := b0 + 6
    let bPoly := negSinPoly11Block (b0 + 5) b1
    let bCos : List (OxI.NNode 6) := [mkc remQ, if negSign then mk2 2 (b1+17) (b1+18) else mk2 3
      (b1+17) (b1+18)]
    let b2 := b1 + 20
    let bu1 := upsBlock x1 x2 x6 b2; let bu2 := upsBlock x1 x3 x5 (b2 + 6)
    let b3 := b2 + 12
    let bSu : List (OxI.NNode 6) := [mks (b2+5) u0 u1 u2 u3, mks (b2+11) v0 v1 v2 v3, mk2 4 b3
      (b3+1)]
    let b4 := b3 + 3
    let bS : List (OxI.NNode 6) := [mk2 2 6 7, mk2 2 b4 8, mk2 2 9 10, mk2 2 (b4+2) 11, mk2 2
      (b4+1) (b4+3)]
    let b5 := b4 + 5
    let bd4 := d4Block x1 x2 x3 x4 x5 x6 (b4+4) b5
    let b6 := b5 + 9
    let bRoot : List (OxI.NNode 6) := [mk2 4 (b1+19) (b3+2), if negSign then mk2 3 (b5+8) b6 else
      mk2 3 b6 (b5+8)]
    ∃ ff fs, FoldI evalLpFunI (bRho ++ bT ++ bPoly ++ bCos ++ bu1 ++ bu2 ++ bSu ++ bS ++ bd4 ++
      bRoot) accL = some (ff :: fs) ∧
      (∀ x,
        let t := fL x * (rho (x i1))⁻¹ - Real.pi / 2
        let c := if negSign then negSinPoly11 t + (qrToQ remQ : ℝ) else negSinPoly11 t - (qrToQ
          remQ : ℝ)
        let su := Real.sqrt (upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)) *
                  Real.sqrt (upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5))
        let d4 := deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5) (x
          i6 * x i6)
        ff x = if negSign then d4 - c * su else c * su - d4) := by
  intro i1 i2 i3 i4 i5 i6 hpermS
  obtain ⟨mRho, hfRho, hlRho⟩ := fold_rhoBlock i1 accL hinvL
  rw [hlL_eq] at hfRho
  set accR := ((fun x => rho (x i1)) :: mRho) ++ accL
  have hinvR : LpPreludeInv accR := hinvL.append _
  have hlR : accR.length = b0 + 3 := by simp [accR, hlRho, hlL_eq]; omega
  have hgRho : idxGetG accR (b0 + 2) = some (fun x => rho (x i1)) := by
    rw [show b0 + 2 = accL.length + mRho.length from by simp [hlL_eq, hlRho]]; exact
      get_head_lp _ mRho accL
  have hgLR : idxGetG accR idxL = some fL := by
    rw [idxGetG_append _ accL idxL (by omega), hgetL]
  set fInv : (Fin 6 → ℝ) → ℝ := fun x => (rho (x i1))⁻¹
  set fDiv : (Fin 6 → ℝ) → ℝ := fun x => fL x * fInv x
  set fT   : (Fin 6 → ℝ) → ℝ := fun x => fDiv x - Real.pi / 2
  have hfT : FoldI evalLpFunI [mk2 5 (b0+2) 0, mk2 4 idxL (b0+3), mk2 3 (b0+4) 17] accR =
      some ([fT, fDiv, fInv] ++ accR) := by
    have s0 : evalLpFunI accR (mk2 5 (b0+2) 0) = some fInv := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hgRho]
    have s1 : evalLpFunI ([fInv] ++ accR) (mk2 4 idxL (b0+3)) = some fDiv := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append [fInv] accR idxL (by omega), hgLR, show b0+3 = accR.length + [].length
        from by simp [hlR], get_head_lp fInv [] accR]
    have s2 : evalLpFunI ([fDiv, fInv] ++ accR) (mk2 3 (b0+4) 17) = some fT := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b0+4 = accR.length + [fInv].length from by simp [hlR], get_head_lp fDiv _ accR,
          idxGetG_append _ accR 17 (by have := hinvR.hlen; omega), hinvR.hPi2]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))
  set accT := [fT, fDiv, fInv] ++ accR
  have hinvT : LpPreludeInv accT := hinvR.append _
  have hlT : accT.length = b0 + 6 := by simp [accT, hlR]
  have hgT : idxGetG accT (b0 + 5) = some fT := by
    rw [show b0 + 5 = accR.length + [fDiv, fInv].length from by simp [hlR]]; exact get_head_lp fT
      _ accR
  obtain ⟨mPoly, hfPoly, hlPoly⟩ := fold_negSinPoly11Block (b0 + 5) accT fT hgT (by omega)
  rw [hlT] at hfPoly
  set fNS : (Fin 6 → ℝ) → ℝ := fun x => negSinPoly11 (fT x)
  set accP := (fNS :: mPoly) ++ accT
  have hinvP : LpPreludeInv accP := hinvT.append _
  have hlP : accP.length = b0 + 6 + 18 := by simp [accP, hlPoly, hlT]; omega
  have hgNS : idxGetG accP (b0 + 6 + 17) = some fNS := by
    rw [show b0 + 6 + 17 = accT.length + mPoly.length from by simp [hlT, hlPoly]]; exact
      get_head_lp fNS mPoly accT
  set fRem : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ remQ : ℝ)
  set fCos : (Fin 6 → ℝ) → ℝ := if negSign then fun x => fNS x + fRem x else fun x => fNS x - fRem
    x
  have hfCos : FoldI evalLpFunI [mkc remQ, if negSign then mk2 2 (b0+6+17) (b0+6+18) else mk2 3
    (b0+6+17) (b0+6+18)] accP =
      some ([fCos, fRem] ++ accP) := by
    have s0 : evalLpFunI accP (mkc remQ) = some fRem := rfl
    have s1 : evalLpFunI ([fRem] ++ accP) (if negSign then mk2 2 (b0+6+17) (b0+6+18) else mk2 3
      (b0+6+17) (b0+6+18)) = some fCos := by
      cases negSign <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLpFunI, evalLpFun, mk2, fCos]
        rw [idxGetG_append [fRem] accP (b0+6+17) (by omega), hgNS,
            show b0+6+18 = accP.length + [].length from by simp [hlP], get_head_lp fRem [] accP]
    exact fold_cons_eq s0 (fold_cons_eq s1 rfl)
  set accC := [fCos, fRem] ++ accP
  have hinvC : LpPreludeInv accC := hinvP.append _
  have hlC : accC.length = b0 + 6 + 20 := by simp [accC, hlP]
  have hgCos : idxGetG accC (b0 + 6 + 19) = some fCos := by
    rw [show b0 + 6 + 19 = accP.length + [fRem].length from by simp [hlP]]; exact get_head_lp fCos
      [fRem] accP
  set b2 := b0 + 6 + 20
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock i1 i2 i6 accC hinvC; rw [hlC] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
  set accU1 := (fu1 :: mu1) ++ accC
  have hinvU1 : LpPreludeInv accU1 := hinvC.append _
  have hlU1 : accU1.length = b2 + 6 := by simp [accU1, hlu1, hlC, b2]; omega
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock i1 i3 i5 accU1 hinvU1; rw [hlU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5)
  set accU2 := (fu2 :: mu2) ++ accU1
  have hinvU2 : LpPreludeInv accU2 := hinvU1.append _
  have hlU2 : accU2.length = b2 + 12 := by simp [accU2, hlu2, hlU1]; omega
  set b3 := b2 + 12
  have hgu1 : idxGetG accU2 (b2 + 5) = some fu1 := by
    rw [idxGetG_append _ accU1 (b2 + 5) (by omega), show b2 + 5 = accC.length + mu1.length from by
      simp [hlC, hlu1, b2]]
    exact get_head_lp fu1 mu1 accC
  have hgu2 : idxGetG accU2 (b2 + 11) = some fu2 := by
    rw [show b2 + 11 = accU1.length + mu2.length from by simp [hlU1, hlu2]]; exact get_head_lp fu2
      mu2 accU1
  set fs1 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fu1 x)
  set fs2 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fu2 x)
  set fsu : (Fin 6 → ℝ) → ℝ := fun x => fs1 x * fs2 x
  have hfSu : FoldI evalLpFunI [mks (b2+5) u0 u1 u2 u3, mks (b2+11) v0 v1 v2 v3, mk2 4 b3 (b3+1)]
    accU2 =
      some ([fsu, fs2, fs1] ++ accU2) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl))
    · simp only [evalLpFunI, evalLpFun, mks]; rw [hgu1]
    · simp only [evalLpFunI, evalLpFun, mks]; rw [idxGetG_cons_old _ _ _ (by omega), hgu2]
    · simp only [evalLpFunI, evalLpFun, mk2]
      rw [show fs2 :: fs1 :: accU2 = [fs2, fs1] ++ accU2 from rfl,
          show b3 + 1 = accU2.length + [fs1].length from by simp [hlU2, b3], get_head_lp fs2 [fs1]
            accU2,
          show b3 = accU2.length + [].length from by simp [hlU2, b3], get_in_m_lp [fs2] [] accU2
            fs1]
  set accSu := [fsu, fs2, fs1] ++ accU2
  have hinvSu : LpPreludeInv accSu := hinvU2.append _
  have hlSu : accSu.length = b3 + 3 := by simp [accSu, hlU2, b3]
  set b4 := b3 + 3
  set s0f : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
  set s1f : (Fin 6 → ℝ) → ℝ := fun x => s0f x + x 2 * x 2
  set s2f : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3 + x 4 * x 4
  set s3f : (Fin 6 → ℝ) → ℝ := fun x => s2f x + x 5 * x 5
  have hfS : FoldI evalLpFunI [mk2 2 6 7, mk2 2 b4 8, mk2 2 9 10, mk2 2 (b4+2) 11, mk2 2 (b4+1)
    (b4+3)] accSu =
      some ([sumX, s3f, s2f, s1f, s0f] ++ accSu) :=
    fold_sumXBlock accSu hinvSu b4 hlSu
  set accS := [sumX, s3f, s2f, s1f, s0f] ++ accSu
  have hinvS : LpPreludeInv accS := hinvSu.append _
  have hlS : accS.length = b4 + 5 := by simp [accS, hlSu, b4]
  have hgS : idxGetG accS (b4 + 4) = some sumX := by
    rw [show b4 + 4 = accSu.length + [s3f, s2f, s1f, s0f].length from by simp [hlSu, b4]]; exact
      get_head_lp sumX _ accSu
  obtain ⟨md4, hfd4, hld4⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 (b4 + 4) accS hinvS hgS (by omega)
    hpermS
  rw [hlS] at hfd4
  set fd4 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 *
    x i4) (x i5 * x i5) (x i6 * x i6)
  set accD4 := (fd4 :: md4) ++ accS
  have hlD4 : accD4.length = b4 + 5 + 9 := by simp [accD4, hld4, hlS]; omega
  set fProd : (Fin 6 → ℝ) → ℝ := fun x => fCos x * fsu x
  set fRoot : (Fin 6 → ℝ) → ℝ := if negSign then fun x => fd4 x - fProd x else fun x => fProd x -
    fd4 x
  have hgCosD4 : idxGetG accD4 (b0 + 6 + 19) = some fCos := by
    have hm : accD4 = ((fd4 :: md4) ++ [sumX, s3f, s2f, s1f, s0f] ++ [fsu, fs2, fs1] ++ (fu2 ::
      mu2) ++ (fu1 :: mu1)) ++ accC := by
      simp [accD4, accS, accSu, accU2, accU1, List.append_assoc]
    rw [hm, idxGetG_append _ accC _ (by omega), hgCos]
  have hgSuD4 : idxGetG accD4 (b3 + 2) = some fsu := by
    have hm : accD4 = ((fd4 :: md4) ++ [sumX, s3f, s2f, s1f, s0f]) ++ accSu := by simp [accD4,
      accS, List.append_assoc]
    rw [hm, idxGetG_append _ accSu _ (by omega), show b3 + 2 = accU2.length + [fs2, fs1].length
      from by simp [hlU2, b3]]
    exact get_head_lp fsu _ accU2
  have hgD4 : idxGetG accD4 (b4 + 5 + 8) = some fd4 := by
    rw [show b4 + 5 + 8 = accS.length + md4.length from by simp [hlS, hld4]]; exact get_head_lp
      fd4 md4 accS
  have hfRoot : FoldI evalLpFunI [mk2 4 (b0+6+19) (b3+2),
      if negSign then mk2 3 (b4+5+8) (b4+5+9) else mk2 3 (b4+5+9) (b4+5+8)] accD4 =
      some (fRoot :: fProd :: accD4) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgCosD4, hgSuD4]
    · cases negSign <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, evalLpFunI, evalLpFun, mk2, fRoot]
        rw [idxGetG_cons_old fProd accD4 (b4 + 5 + 8) (by omega), hgD4, show b4+5+9 = accD4.length
          from hlD4.symm, idxGetG_cons_top fProd accD4]
  refine ⟨fRoot, fProd :: accD4, ?_, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain hfRho hfT) hfPoly) hfCos) hfu1) hfu2) hfSu) hfS) hfd4) hfRoot
    simp only [List.append_assoc] at hall ⊢; exact hall
  · cases negSign <;> simp [fRoot, fProd, fCos, fRem, fNS, fT, fDiv, fInv, fsu, fs1, fs2, fu1,
    fu2, fd4]

theorem fold_mkRhazimCosNodes (rhSlot : Fin 3) (negSign : Bool) (Lc0 : OxI.QR) (Ly : Fin 6 → OxI.QR)
    (remQ u0 u1 u2 u3 v0 v1 v2 v3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkRhazimCosNodes rhSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3)
      [] =
      some (ff :: fs) ∧
      (∀ x, ff x = rhazimCosTarget rhSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ))
        (qrToQ remQ : ℝ) x) := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  set fL0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ Lc0 : ℝ)
  have hfL0 : FoldI evalLpFunI [mkc Lc0] acc0 = some (fL0 :: acc0) := rfl
  set acc1 := fL0 :: acc0
  have hl1 : acc1.length = 25 := by simp [acc1, hl0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append [fL0]
  have htop1 : idxGetG acc1 (acc1.length - 1) = some fL0 := by
    simp only [acc1, List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top fL0 acc0
  obtain ⟨fL, mL, hfLAff, hlL, hfL_eq⟩ := fold_appendAffineTerms Ly 0 acc1 fL0 hinv1 htop1
  rw [hl1, show 25 - 1 = 24 from rfl] at hfLAff
  set accL := fL :: mL
  have hlL_eq : accL.length = 25 + (appendAffineTerms Ly 0 24 25).length := by simpa [accL, hl1]
    using hlL
  obtain ⟨pL, hpL⟩ := foldI_preserves_suffix _ acc1 accL hfLAff
  have hinvL : LpPreludeInv accL := by rw [hpL]; exact hinv1.append pL
  set idxL := 24 + (appendAffineTerms Ly 0 24 25).length
  set b0 := 25 + (appendAffineTerms Ly 0 24 25).length
  have hgetL : idxGetG accL idxL = some fL := by
    have heq : idxL = mL.length := by
      have : (fL :: mL).length = b0 := hlL_eq
      simp only [List.length_cons] at this
      omega
    rw [heq]; exact idxGetG_cons_top fL mL
  have hfL_clean : ∀ x, fL x = (qrToQ Lc0 : ℝ) + ∑ i : Fin 6, x i * (qrToQ (Ly i) : ℝ) := by
    intro x; rw [hfL_eq x]
    have hsum : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (Ly i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (Ly i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum]
  have hpreL : FoldI evalLpFunI (lpPreludeNodes ++ [mkc Lc0] ++ appendAffineTerms Ly 0 24 25) [] =
    some accL := by
    have h := fold_append_chain (fold_append_chain hf0 hfL0) hfLAff
    simp only [List.append_assoc] at h ⊢; exact h
  have htail := fold_rhazim_cos_tail negSign remQ u0 u1 u2 u3 v0 v1 v2 v3
    accL b0 idxL fL hlL_eq hinvL hgetL (by dsimp [idxL, b0]; omega)
  fin_cases rhSlot
  · obtain ⟨ff, fs, htl, hff⟩ := htail 0 1 2 3 4 5 (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreL htl
      unfold mkRhazimCosNodes cycPerm; dsimp only; simp only [List.append_assoc] at hall ⊢; exact
        hall
    · rw [hff x, hfL_clean x]; cases negSign <;> simp [rhazimCosTarget]
  · obtain ⟨ff, fs, htl, hff⟩ := htail 1 2 0 4 5 3 (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreL htl
      unfold mkRhazimCosNodes cycPerm; dsimp only; simp only [List.append_assoc] at hall ⊢; exact
        hall
    · rw [hff x, hfL_clean x]; cases negSign <;> simp [rhazimCosTarget]
  · obtain ⟨ff, fs, htl, hff⟩ := htail 2 0 1 5 3 4 (fun x => by unfold sumX; ring)
    refine ⟨ff, fs, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreL htl
      unfold mkRhazimCosNodes cycPerm; dsimp only; simp only [List.append_assoc] at hall ⊢; exact
        hall
    · rw [hff x, hfL_clean x]; cases negSign <;> simp [rhazimCosTarget]

theorem rhazimCos_pos_of_treeL2Plus (rhSlot : Fin 3) (negSign : Bool) (Lc0 : OxI.QR)
    (Ly : Fin 6 → OxI.QR) (remQ : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkRhazimCosAdapter rhSlot negSign Lc0 Ly remQ] guard symPairs root
      tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < rhazimCosTarget rhSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ)) (qrToQ remQ :
        ℝ) x := by
  refine checkLpTreeL2Plus_single_sound (mkRhazimCosAdapter rhSlot negSign Lc0 Ly remQ) _ guard root
    ?_ ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkRhazimCosAdapter at h
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      unfold mkRhazimCosNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · exact vocab_appendAffine Ly 6 0 _ _ rfl nd h
      · exact vocab_rho _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl
        <;> simp
      · exact vocab_negSinPoly11Block _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | hlast
        · simp
        · cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
            subst hlast <;> simp
      · exact vocab_ups _ _ _ _ nd h
      · exact vocab_ups _ _ _ _ nd h
      · simp only [mks, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | hlast
        · simp
        · cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
            subst hlast <;> simp
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkRhazimCosNodes rhSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1
        v2 v3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [mkRhazimCosAdapter] at hne

/-! ### L2+ DAG 2: `mkSolTanNodes` -/

/-- Solid-angle comparison after inserting the certified tangent bound. -/
noncomputable def solTanTarget (negSign useSq : Bool) (uc0 : ℝ) (uy : Fin 6 → ℝ) (rem : ℝ)
    (x : Fin 6 → ℝ) : ℝ :=
  let u := uc0 + ∑ i : Fin 6, x i * uy i
  let D := deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  let ea := twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  if useSq then
    if !negSign then
      D * ((cosPoly10 u - rem) * (cosPoly10 u - rem)) - (ea * ea) * ((sinPoly9 u + rem) * (sinPoly9
        u + rem))
    else
      (ea * ea) * ((sinPoly9 u - rem) * (sinPoly9 u - rem)) - D * ((cosPoly10 u + rem) * (cosPoly10
        u + rem))
  else
    if !negSign then
      Real.sqrt D * (cosPoly10 u - rem) - ea * (sinPoly9 u + rem)
    else
      ea * (sinPoly9 u - rem) - Real.sqrt D * (cosPoly10 u + rem)

private theorem fold_sol_tan_finish (negSign useSq : Bool) (uc0 : OxI.QR)
    (uy : Fin 6 → OxI.QR) (remQ s0 s1 s2 s3 : OxI.QR)
    (accE : List ((Fin 6 → ℝ) → ℝ)) (fU fDel e8 e9 : (Fin 6 → ℝ) → ℝ)
    (hfU_clean : ∀ x, fU x = (qrToQ uc0 : ℝ) + ∑ i : Fin 6, x i * (qrToQ (uy i) : ℝ))
    (hfDel_clean : ∀ x, fDel x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (he8_clean : ∀ x, e8 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (h_e9 : e9 = fun _ => (qrToQ remQ : ℝ)) :
    let uIdx := 24 + (appendAffineTerms uy 0 24 25).length
    let b := 25 + (appendAffineTerms uy 0 24 25).length
    let b1 := b + 31
    let b3 := b1 + 6 + 15
    let b4 := b3 + 10
    let fCos (x : Fin 6 → ℝ) := cosPoly10 (fU x)
    let fSin (x : Fin 6 → ℝ) := sinPoly9 (fU x)
    accE.length = b4 →
    idxGetG accE (b + 16) = some fCos →
    idxGetG accE (b + 30) = some fSin →
    idxGetG accE (b1 + 6 + 14) = some fDel →
    idxGetG accE (b3 + 8) = some e8 →
    idxGetG accE (b3 + 9) = some e9 →
    (FoldI evalLpFunI
      (lpPreludeNodes ++ [mkc uc0] ++ appendAffineTerms uy 0 24 25 ++ cosSinPolyBlock uIdx b ++
       [mk2 2 7 8, mk2 3 b1 9, mk2 2 6 8, mk2 3 (b1+2) 10, mk2 2 6 7, mk2 3 (b1+4) 11] ++
       deltaFromABlock 6 7 8 (b1+1) (b1+3) (b1+5) (b1+6) ++
       [mk2 4 1 2, mk2 4 0 b3, mk2 4 (b3+1) 14, mk2 4 0 (b1+1), mk2 4 1 (b1+3),
        mk2 2 (b3+3) (b3+4), mk2 4 2 (b1+5), mk2 2 (b3+5) (b3+6), mk2 2 (b3+2) (b3+7), mkc remQ]) []
          = some accE) →
    ∃ ff fs, FoldI evalLpFunI (mkSolTanNodes negSign useSq uc0 uy remQ s0 s1 s2 s3) [] =
      some (ff :: fs) ∧
      (∀ x, ff x = solTanTarget negSign useSq (qrToQ uc0 : ℝ) (fun i => (qrToQ (uy i) : ℝ)) (qrToQ
        remQ : ℝ) x) := by
  intro uIdx b b1 b3 b4 fCos fSin hlE hgCosE hgSinE hgDelE hgEAE hgRqE hpreE
  have goE : ∀ m idx, idx < b4 → idxGetG (m ++ accE) idx = idxGetG accE idx := fun m idx hi =>
    idxGetG_append m accE idx (by omega)
  cases useSq <;> cases negSign
  · -- useSq=false, negSign=false
    set t0 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fDel x)
    set t1 : (Fin 6 → ℝ) → ℝ := fun x => fCos x - e9 x
    set t2 : (Fin 6 → ℝ) → ℝ := fun x => fSin x + e9 x
    set t3 : (Fin 6 → ℝ) → ℝ := fun x => t0 x * t1 x
    set t4 : (Fin 6 → ℝ) → ℝ := fun x => e8 x * t2 x
    set t5 : (Fin 6 → ℝ) → ℝ := fun x => t3 x - t4 x
    have hfT : FoldI evalLpFunI [mks (b1+6+14) s0 s1 s2 s3, mk2 3 (b+16) (b3+9), mk2 2 (b+30)
      (b3+9),
        mk2 4 b4 (b4+1), mk2 4 (b3+8) (b4+2), mk2 3 (b4+3) (b4+4)] accE = some (t5 :: [t4, t3, t2,
          t1, t0] ++ accE) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
        ?_ (fold_cons_app ?_ rfl)))))
      · simp only [evalLpFunI, evalLpFun, mks]; rw [hgDelE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t0] _ (by omega), hgCosE, goE [t0] _ (by
        omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t1, t0] _ (by omega), hgSinE, goE [t1, t0]
        _ (by omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+1 = b4 + [t0].length from rfl, lp_st
        accE hlE t1 [t2] _, show b4 = b4 + [].length from rfl, lp_st accE hlE t0 [t2, t1] []]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t3, t2, t1, t0] _ (by omega), hgEAE, show
        b4+2 = b4 + [t1, t0].length from rfl, lp_st accE hlE t2 [t3] _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+3 = b4 + [t2, t1, t0].length from rfl,
        lp_st accE hlE t3 [t4] _, show b4+4 = b4 + [t3, t2, t1, t0].length from rfl, lp_hd accE hlE
        t4 _]
    refine ⟨t5, [t4, t3, t2, t1, t0] ++ accE, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreE hfT; unfold mkSolTanNodes; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall
    · simp only [solTanTarget, t5, t4, t3, t2, t1, t0, fCos, fSin, hfU_clean x, hfDel_clean x,
      he8_clean x, h_e9]; simp
  · -- useSq=false, negSign=true
    set t0 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fDel x)
    set t1 : (Fin 6 → ℝ) → ℝ := fun x => fCos x + e9 x
    set t2 : (Fin 6 → ℝ) → ℝ := fun x => fSin x - e9 x
    set t3 : (Fin 6 → ℝ) → ℝ := fun x => e8 x * t2 x
    set t4 : (Fin 6 → ℝ) → ℝ := fun x => t0 x * t1 x
    set t5 : (Fin 6 → ℝ) → ℝ := fun x => t3 x - t4 x
    have hfT : FoldI evalLpFunI [mks (b1+6+14) s0 s1 s2 s3, mk2 2 (b+16) (b3+9), mk2 3 (b+30)
      (b3+9),
        mk2 4 (b3+8) (b4+2), mk2 4 b4 (b4+1), mk2 3 (b4+3) (b4+4)] accE = some (t5 :: [t4, t3, t2,
          t1, t0] ++ accE) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
        ?_ (fold_cons_app ?_ rfl)))))
      · simp only [evalLpFunI, evalLpFun, mks]; rw [hgDelE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t0] _ (by omega), hgCosE, goE [t0] _ (by
        omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t1, t0] _ (by omega), hgSinE, goE [t1, t0]
        _ (by omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t2, t1, t0] _ (by omega), hgEAE, show b4+2
        = b4 + [t1, t0].length from rfl, lp_hd accE hlE t2 _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+1 = b4 + [t0].length from rfl, lp_st
        accE hlE t1 [t3, t2] _, show b4 = b4 + [].length from rfl, lp_st accE hlE t0 [t3, t2, t1]
        []]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+3 = b4 + [t2, t1, t0].length from rfl,
        lp_st accE hlE t3 [t4] _, show b4+4 = b4 + [t3, t2, t1, t0].length from rfl, lp_hd accE hlE
        t4 _]
    refine ⟨t5, [t4, t3, t2, t1, t0] ++ accE, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreE hfT; unfold mkSolTanNodes; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall
    · simp only [solTanTarget, t5, t4, t3, t2, t1, t0, fCos, fSin, hfU_clean x, hfDel_clean x,
      he8_clean x, h_e9]; simp
  · -- useSq=true, negSign=false
    set t0 : (Fin 6 → ℝ) → ℝ := fun x => e8 x * e8 x
    set t1 : (Fin 6 → ℝ) → ℝ := fun x => fCos x - e9 x
    set t2 : (Fin 6 → ℝ) → ℝ := fun x => fSin x + e9 x
    set t3 : (Fin 6 → ℝ) → ℝ := fun x => t1 x * t1 x
    set t4 : (Fin 6 → ℝ) → ℝ := fun x => fDel x * t3 x
    set t5 : (Fin 6 → ℝ) → ℝ := fun x => t2 x * t2 x
    set t6 : (Fin 6 → ℝ) → ℝ := fun x => t0 x * t5 x
    set t7 : (Fin 6 → ℝ) → ℝ := fun x => t4 x - t6 x
    have hfT : FoldI evalLpFunI [mk2 4 (b3+8) (b3+8), mk2 3 (b+16) (b3+9), mk2 2 (b+30) (b3+9),
        mk2 4 (b4+1) (b4+1), mk2 4 (b1+6+14) (b4+3), mk2 4 (b4+2) (b4+2), mk2 4 b4 (b4+5),
        mk2 3 (b4+4) (b4+6)] accE = some (t7 :: [t6, t5, t4, t3, t2, t1, t0] ++ accE) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
        ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl)))))))
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgEAE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t0] _ (by omega), hgCosE, goE [t0] _ (by
        omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t1, t0] _ (by omega), hgSinE, goE [t1, t0]
        _ (by omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+1 = b4 + [t0].length from rfl, lp_st
        accE hlE t1 [t2] _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t3, t2, t1, t0] _ (by omega), hgDelE, show
        b4+3 = b4 + [t2, t1, t0].length from rfl, lp_hd accE hlE t3 _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+2 = b4 + [t1, t0].length from rfl, lp_st
        accE hlE t2 [t4, t3] _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+5 = b4 + [t4, t3, t2, t1, t0].length
        from rfl, lp_hd accE hlE t5 _, show b4 = b4 + [].length from rfl, lp_st accE hlE t0 [t5, t4,
        t3, t2, t1] []]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+4 = b4 + [t3, t2, t1, t0].length from
        rfl, lp_st accE hlE t4 [t6, t5] _, show b4+6 = b4 + [t5, t4, t3, t2, t1, t0].length from
        rfl, lp_hd accE hlE t6 _]
    refine ⟨t7, [t6, t5, t4, t3, t2, t1, t0] ++ accE, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreE hfT; unfold mkSolTanNodes; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall
    · simp only [solTanTarget, t7, t6, t5, t4, t3, t2, t1, t0, fCos, fSin, hfU_clean x, hfDel_clean
      x, he8_clean x, h_e9]; simp
  · -- useSq=true, negSign=true
    set t0 : (Fin 6 → ℝ) → ℝ := fun x => e8 x * e8 x
    set t1 : (Fin 6 → ℝ) → ℝ := fun x => fCos x + e9 x
    set t2 : (Fin 6 → ℝ) → ℝ := fun x => fSin x - e9 x
    set t3 : (Fin 6 → ℝ) → ℝ := fun x => t2 x * t2 x
    set t4 : (Fin 6 → ℝ) → ℝ := fun x => t0 x * t3 x
    set t5 : (Fin 6 → ℝ) → ℝ := fun x => t1 x * t1 x
    set t6 : (Fin 6 → ℝ) → ℝ := fun x => fDel x * t5 x
    set t7 : (Fin 6 → ℝ) → ℝ := fun x => t4 x - t6 x
    have hfT : FoldI evalLpFunI [mk2 4 (b3+8) (b3+8), mk2 2 (b+16) (b3+9), mk2 3 (b+30) (b3+9),
        mk2 4 (b4+2) (b4+2), mk2 4 b4 (b4+3), mk2 4 (b4+1) (b4+1), mk2 4 (b1+6+14) (b4+5),
        mk2 3 (b4+4) (b4+6)] accE = some (t7 :: [t6, t5, t4, t3, t2, t1, t0] ++ accE) := by
      refine fold_cons_start ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app
        ?_ (fold_cons_app ?_ (fold_cons_app ?_ (fold_cons_app ?_ rfl)))))))
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgEAE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t0] _ (by omega), hgCosE, goE [t0] _ (by
        omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t1, t0] _ (by omega), hgSinE, goE [t1, t0]
        _ (by omega), hgRqE]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+2 = b4 + [t1, t0].length from rfl, lp_hd
        accE hlE t2 _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+3 = b4 + [t2, t1, t0].length from rfl,
        lp_hd accE hlE t3 _, show b4 = b4 + [].length from rfl, lp_st accE hlE t0 [t3, t2, t1] []]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+1 = b4 + [t0].length from rfl, lp_st
        accE hlE t1 [t4, t3, t2] _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [goE [t5, t4, t3, t2, t1, t0] _ (by omega),
        hgDelE, show b4+5 = b4 + [t4, t3, t2, t1, t0].length from rfl, lp_hd accE hlE t5 _]
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+4 = b4 + [t3, t2, t1, t0].length from
        rfl, lp_st accE hlE t4 [t6, t5] _, show b4+6 = b4 + [t5, t4, t3, t2, t1, t0].length from
        rfl, lp_hd accE hlE t6 _]
    refine ⟨t7, [t6, t5, t4, t3, t2, t1, t0] ++ accE, ?_, fun x => ?_⟩
    · have hall := fold_append_chain hpreE hfT; unfold mkSolTanNodes; dsimp only; simp only
      [List.append_assoc] at hall ⊢; exact hall
    · simp only [solTanTarget, t7, t6, t5, t4, t3, t2, t1, t0, fCos, fSin, hfU_clean x, hfDel_clean
      x, he8_clean x, h_e9]; simp

theorem fold_mkSolTanNodes (negSign useSq : Bool) (uc0 : OxI.QR) (uy : Fin 6 → OxI.QR)
    (remQ s0 s1 s2 s3 : OxI.QR) : ∃ ff fs, FoldI evalLpFunI
    (mkSolTanNodes negSign useSq uc0 uy remQ s0 s1 s2 s3) [] = some (ff :: fs) ∧ (∀ x, ff x =
    solTanTarget negSign useSq (qrToQ uc0 : ℝ) (fun i => (qrToQ (uy i) : ℝ)) (qrToQ remQ : ℝ) x)
    := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  set fU0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ uc0 : ℝ)
  have hfU0 : FoldI evalLpFunI [mkc uc0] acc0 = some (fU0 :: acc0) := rfl
  set acc1 := fU0 :: acc0
  have hl1 : acc1.length = 25 := by simp [acc1, hl0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append [fU0]
  have htop1 : idxGetG acc1 (acc1.length - 1) = some fU0 := by
    simp only [acc1, List.length_cons, Nat.add_sub_cancel]; exact idxGetG_cons_top fU0 acc0
  obtain ⟨fU, mU, hfUAff, hlU, hfU_eq⟩ := fold_appendAffineTerms uy 0 acc1 fU0 hinv1 htop1
  rw [hl1, show 25 - 1 = 24 from rfl] at hfUAff
  set accU := fU :: mU
  have hlU_eq : accU.length = 25 + (appendAffineTerms uy 0 24 25).length := by simpa [accU, hl1]
    using hlU
  obtain ⟨pU, hpU⟩ := foldI_preserves_suffix _ acc1 accU hfUAff
  have hinvU : LpPreludeInv accU := by rw [hpU]; exact hinv1.append pU
  set uIdx := 24 + (appendAffineTerms uy 0 24 25).length
  set b := 25 + (appendAffineTerms uy 0 24 25).length
  have hgetU : idxGetG accU uIdx = some fU := by
    have heq : uIdx = mU.length := by
      have : (fU :: mU).length = b := hlU_eq
      simp only [List.length_cons] at this
      omega
    rw [heq]; exact idxGetG_cons_top fU mU
  have hfU_clean : ∀ x, fU x = (qrToQ uc0 : ℝ) + ∑ i : Fin 6, x i * (qrToQ (uy i) : ℝ) := by
    intro x; rw [hfU_eq x]
    have hsum : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (uy i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (uy i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum]
  obtain ⟨mCS, hfCS, hlCS, hgCos, hgSin⟩ := fold_cosSinPolyBlock uIdx accU fU hgetU (by omega)
  rw [hlU_eq] at hfCS hgCos hgSin
  set fCos : (Fin 6 → ℝ) → ℝ := fun x => cosPoly10 (fU x)
  set fSin : (Fin 6 → ℝ) → ℝ := fun x => sinPoly9 (fU x)
  set accCS := mCS ++ accU
  have hinvCS : LpPreludeInv accCS := hinvU.append mCS
  have hlCS_eq : accCS.length = b + 31 := by simp [accCS, hlCS, hlU_eq, b]; omega
  set b1 := b + 31
  set a1_0 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1 + x 2 * x 2
  set a1_1 : (Fin 6 → ℝ) → ℝ := fun x => a1_0 x - x 3 * x 3
  set a2_0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 2 * x 2
  set a2_1 : (Fin 6 → ℝ) → ℝ := fun x => a2_0 x - x 4 * x 4
  set a3_0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
  set a3_1 : (Fin 6 → ℝ) → ℝ := fun x => a3_0 x - x 5 * x 5
  set mA := [a3_1, a3_0, a2_1, a2_0, a1_1, a1_0]
  have hfA : FoldI evalLpFunI [mk2 2 7 8, mk2 3 b1 9, mk2 2 6 8, mk2 3 (b1+2) 10, mk2 2 6 7, mk2 3
    (b1+4) 11] accCS = some (mA ++ accCS) := by
    have h24 : 24 ≤ accCS.length := hinvCS.hlen
    have gx : ∀ m (j : Fin 6) (k : Nat), k = 6 + j.val → idxGetG (m ++ accCS) k = some (fun x => x j
      * x j) := fun m j k hk => by
      subst hk; rw [idxGetG_append m accCS (6 + j.val) (by omega)]; exact hinvCS.hx j
    have k0 : evalLpFunI accCS (mk2 2 7 8) = some a1_0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hx_at hinvCS 1 7, hx_at hinvCS 2 8]
    have k1 : evalLpFunI ([a1_0] ++ accCS) (mk2 3 b1 9) = some a1_1 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b1 = accCS.length + [].length from by simp
        [hlCS_eq, b1], get_head_lp a1_0 [] accCS, gx _ 3 9 rfl]
    have k2 : evalLpFunI ([a1_1, a1_0] ++ accCS) (mk2 2 6 8) = some a2_0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [gx _ 0 6 rfl, gx _ 2 8 rfl]
    have k3 : evalLpFunI ([a2_0, a1_1, a1_0] ++ accCS) (mk2 3 (b1+2) 10) = some a2_1 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b1+2 = accCS.length + [a1_1, a1_0].length
        from by simp [hlCS_eq, b1], get_head_lp a2_0 _ accCS, gx _ 4 10 rfl]
    have k4 : evalLpFunI ([a2_1, a2_0, a1_1, a1_0] ++ accCS) (mk2 2 6 7) = some a3_0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [gx _ 0 6 rfl, gx _ 1 7 rfl]
    have k5 : evalLpFunI ([a3_0, a2_1, a2_0, a1_1, a1_0] ++ accCS) (mk2 3 (b1+4) 11) = some a3_1 :=
      by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b1+4 = accCS.length + [a2_1, a2_0, a1_1,
        a1_0].length from by simp [hlCS_eq, b1], get_head_lp a3_0 _ accCS, gx _ 5 11 rfl]
    exact fold_cons_eq k0 (fold_cons_eq k1 (fold_cons_eq k2 (fold_cons_eq k3 (fold_cons_eq k4
      (fold_cons_eq k5 rfl)))))
  set accA := mA ++ accCS
  have hinvA : LpPreludeInv accA := hinvCS.append mA
  have hlA : accA.length = b1 + 6 := by simp [accA, mA, hlCS_eq, b1]
  have hga1 : idxGetG accA (b1 + 1) = some a1_1 := by
    rw [show b1+1 = accCS.length + [a1_0].length
    from by simp [hlCS_eq, b1]]
    exact get_in_m_lp [a3_1, a3_0, a2_1, a2_0] [a1_0] accCS a1_1
  have hga2 : idxGetG accA (b1 + 3) = some a2_1 := by
    rw [show b1+3 = accCS.length + [a2_0, a1_1,
    a1_0].length from by simp [hlCS_eq, b1]]
    exact get_in_m_lp [a3_1, a3_0] _ accCS a2_1
  have hga3 : idxGetG accA (b1 + 5) = some a3_1 := by
    rw [show b1+5 = accCS.length + [a3_0, a2_1,
    a2_0, a1_1, a1_0].length from by simp [hlCS_eq, b1]]
    exact get_head_lp a3_1 _ accCS
  obtain ⟨fDel, mDel, hfDel, hlDel, hfDel_eq⟩ := fold_deltaFromABlock 6 7 8 (b1+1) (b1+3) (b1+5)
    accA (fun x => x 0 * x 0) (fun x => x 1 * x 1) (fun x => x 2 * x 2) a1_1 a2_1 a3_1 hinvA
    (hinvA.hx 0) (by have := hinvA.hlen; omega) (hinvA.hx 1) (by have := hinvA.hlen; omega)
    (hinvA.hx 2) (by have := hinvA.hlen; omega) hga1 (by omega) hga2 (by omega) hga3 (by omega)
  rw [hlA] at hfDel
  have hfDel_clean : ∀ x, fDel x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x; rw [hfDel_eq x]; unfold deltaY deltaX; simp only [a1_1, a1_0, a2_1, a2_0, a3_1, a3_0];
      ring
  set accD := (fDel :: mDel) ++ accA
  have hinvD : LpPreludeInv accD := hinvA.append _
  have hlD : accD.length = b1 + 6 + 15 := by simp [accD, hlDel, hlA]; omega
  set b3 := b1 + 6 + 15
  obtain ⟨e0, h_e0⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * x 2)
  obtain ⟨e1, h_e1⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * e0 x)
  obtain ⟨e2, h_e2⟩ := opaque_fn (fun x : Fin 6 → ℝ => e1 x * 2)
  obtain ⟨e3, h_e3⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * a1_1 x)
  obtain ⟨e4, h_e4⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * a2_1 x)
  obtain ⟨e5, h_e5⟩ := opaque_fn (fun x : Fin 6 → ℝ => e3 x + e4 x)
  obtain ⟨e6, h_e6⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 2 * a3_1 x)
  obtain ⟨e7, h_e7⟩ := opaque_fn (fun x : Fin 6 → ℝ => e5 x + e6 x)
  obtain ⟨e8, h_e8⟩ := opaque_fn (fun x : Fin 6 → ℝ => e2 x + e7 x)
  obtain ⟨e9, h_e9⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ remQ : ℝ))
  have he8_clean : ∀ x, e8 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x; unfold twoEulerAY
    simp only [h_e8, h_e7, h_e6, h_e5, h_e4, h_e3, h_e2, h_e1, h_e0, a1_1, a1_0, a2_1, a2_0, a3_1,
      a3_0]
  set mEA := [e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  have hfEA : FoldI evalLpFunI [mk2 4 1 2, mk2 4 0 b3, mk2 4 (b3+1) 14, mk2 4 0 (b1+1), mk2 4 1
      (b1+3), mk2 2 (b3+3) (b3+4), mk2 4 2 (b1+5), mk2 2 (b3+5) (b3+6), mk2 2 (b3+2) (b3+7), mkc
      remQ] accD = some (mEA ++ accD) := by
    have h24 : 24 ≤ accD.length := hinvD.hlen
    have gy : ∀ m (j : Fin 6) (k : Nat), k = j.val → idxGetG (m ++ accD) k = some (fun x => x j) :=
      fun m j k hk => by
      subst hk; rw [idxGetG_append m accD j.val (by omega)]; exact hinvD.hy j
    have goA : ∀ m idx, idx < b1 + 6 → idxGetG (m ++ accD) idx = idxGetG accA idx := fun m idx hi =>
      by
      rw [show m ++ accD = (m ++ (fDel :: mDel)) ++ accA by simp [accD, List.append_assoc]]; exact
        idxGetG_append _ accA idx (by omega)
    have k0 : evalLpFunI accD (mk2 4 1 2) = some e0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw
      [hy_at hinvD 1 1, hy_at hinvD 2 2, h_e0]
    have k1 : evalLpFunI ([e0] ++ accD) (mk2 4 0 b3) = some e1 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [gy _ 0 0 rfl, show b3 = b3 + [].length from rfl, lp_hd accD hlD e0 [],
      h_e1]
    have k2 : evalLpFunI ([e1, e0] ++ accD) (mk2 4 (b3+1) 14) = some e2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b3+1 = b3 + [e0].length from rfl, lp_hd accD hlD e1 _,
      idxGetG_append _ accD 14 (by omega), hinvD.hc2, h_e2]
    have k3 : evalLpFunI ([e2, e1, e0] ++ accD) (mk2 4 0 (b1+1)) = some e3 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [gy _ 0 0 rfl, goA _ (b1+1) (by omega), hga1, h_e3]
    have k4 : evalLpFunI ([e3, e2, e1, e0] ++ accD) (mk2 4 1 (b1+3)) = some e4 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [gy _ 1 1 rfl, goA _ (b1+3) (by omega), hga2, h_e4]
    have k5 : evalLpFunI ([e4, e3, e2, e1, e0] ++ accD) (mk2 2 (b3+3) (b3+4)) = some e5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b3+3 = b3 + [e2, e1, e0].length from rfl, lp_st
      accD hlD e3 [e4] _, show b3+4 = b3 + [e3, e2, e1, e0].length from rfl, lp_hd accD hlD e4 _,
      h_e5]
    have k6 : evalLpFunI ([e5, e4, e3, e2, e1, e0] ++ accD) (mk2 4 2 (b1+5)) = some e6 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [gy _ 2 2 rfl, goA _ (b1+5) (by omega), hga3, h_e6]
    have k7 : evalLpFunI ([e6, e5, e4, e3, e2, e1, e0] ++ accD) (mk2 2 (b3+5) (b3+6)) = some e7 :=
      by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3+5 = b3 + [e4, e3, e2, e1, e0].length
      from rfl, lp_st accD hlD e5 [e6] _, show b3+6 = b3 + [e5, e4, e3, e2, e1, e0].length from rfl,
      lp_hd accD hlD e6 _, h_e7]
    have k8 : evalLpFunI ([e7, e6, e5, e4, e3, e2, e1, e0] ++ accD) (mk2 2 (b3+2) (b3+7)) = some e8
      := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b3+2 = b3 + [e1, e0].length from rfl,
      lp_st accD hlD e2 [e7, e6, e5, e4, e3] _, show b3+7 = b3 + [e6, e5, e4, e3, e2, e1, e0].length
      from rfl, lp_hd accD hlD e7 _, h_e8]
    have k9 : evalLpFunI ([e8, e7, e6, e5, e4, e3, e2, e1, e0] ++ accD) (mkc remQ) = some e9 := by
      rw [h_e9]; rfl
    exact fold_cons_eq k0 (fold_cons_eq k1 (fold_cons_eq k2 (fold_cons_eq k3 (fold_cons_eq k4
      (fold_cons_eq k5 (fold_cons_eq k6 (fold_cons_eq k7 (fold_cons_eq k8 (fold_cons_eq k9
        rfl)))))))))
  set accE := mEA ++ accD
  have hlE : accE.length = b3 + 10 := by simp [accE, mEA, hlD, b3]
  set b4 := b3 + 10
  have hgCosE : idxGetG accE (b + 16) = some fCos := by
    have hm : accE = (mEA ++ (fDel :: mDel) ++ mA) ++ accCS := by simp [accE, accD, accA,
      List.append_assoc]
    rw [hm, idxGetG_append _ accCS _ (by omega), hgCos]
  have hgSinE : idxGetG accE (b + 30) = some fSin := by
    have hm : accE = (mEA ++ (fDel :: mDel) ++ mA) ++ accCS := by simp [accE, accD, accA,
      List.append_assoc]
    rw [hm, idxGetG_append _ accCS _ (by omega), hgSin]
  have hgDelE : idxGetG accE (b1 + 6 + 14) = some fDel := by
    rw [idxGetG_append mEA accD _ (by omega), show b1 + 6 + 14 = accA.length + mDel.length from by
      simp [hlA, hlDel]]
    exact get_head_lp fDel mDel accA
  have hgEAE : idxGetG accE (b3 + 8) = some e8 := by
    rw [show b3 + 8 = accD.length + [e7, e6, e5, e4, e3, e2, e1, e0].length from by simp [hlD, b3]]
    exact get_in_m_lp [e9] _ accD e8
  have hgRqE : idxGetG accE (b3 + 9) = some e9 := by
    rw [show b3 + 9 = accD.length + [e8, e7, e6, e5, e4, e3, e2, e1, e0].length from by simp [hlD,
      b3]]
    exact get_head_lp e9 _ accD
  have hpreE : FoldI evalLpFunI (lpPreludeNodes ++ [mkc uc0] ++ appendAffineTerms uy 0 24 25 ++
      cosSinPolyBlock uIdx b ++
      [mk2 2 7 8, mk2 3 b1 9, mk2 2 6 8, mk2 3 (b1+2) 10, mk2 2 6 7, mk2 3 (b1+4) 11] ++
      deltaFromABlock 6 7 8 (b1+1) (b1+3) (b1+5) (b1+6) ++ [mk2 4 1 2, mk2 4 0 b3, mk2 4 (b3+1)
      14, mk2 4 0 (b1+1), mk2 4 1 (b1+3), mk2 2 (b3+3) (b3+4), mk2 4 2 (b1+5), mk2 2 (b3+5)
      (b3+6), mk2 2 (b3+2) (b3+7), mkc remQ]) [] = some accE := by
    have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hf0 hfU0) hfUAff) hfCS) hfA) hfDel) hfEA
    simp only [List.append_assoc] at hall ⊢; exact hall
  exact fold_sol_tan_finish negSign useSq uc0 uy remQ s0 s1 s2 s3 accE fU fDel e8 e9
    hfU_clean hfDel_clean he8_clean h_e9 hlE hgCosE hgSinE hgDelE hgEAE hgRqE hpreE

theorem solTan_pos_of_treeL2Plus (negSign useSq : Bool) (uc0 : OxI.QR) (uy : Fin 6 → OxI.QR) (remQ :
  OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkSolTanAdapter negSign useSq uc0 uy remQ] guard symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < solTanTarget negSign useSq (qrToQ uc0 : ℝ) (fun i => (qrToQ (uy i) : ℝ)) (qrToQ remQ : ℝ)
        x := by
  refine checkLpTreeL2Plus_single_sound (mkSolTanAdapter negSign useSq uc0 uy remQ) _ guard root ?_
    ?_ symPairs tree hchk
  · have hvoc : ∀ s0 s1 s2 s3 nd, nd ∈ mkSolTanNodes negSign useSq uc0 uy remQ s0 s1 s2 s3 → nd.op ≤
    7 ∨ nd.op = 11 := by
      intro s0 s1 s2 s3 nd h; unfold mkSolTanNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · exact vocab_appendAffine uy 6 0 _ _ rfl nd h
      · exact vocab_cosSinPolyBlock _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mkc, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · cases useSq <;> cases negSign <;>
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mk2, mks,
          List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    intro _ sqrts nd h; unfold mkSolTanAdapter at h
    cases useSq
    · match sqrts with
      | [s0, s1, s2, s3] => exact hvoc s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · match sqrts with
      | [] => exact hvoc ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ nd h
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkSolTanAdapter at hne ⊢
    cases useSq
    · match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkSolTanNodes negSign false uc0 uy remQ s0 s1 s2 s3
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · match sqrts with
      | [] =>
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkSolTanNodes negSign true uc0 uy remQ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
          ⟨0, 0⟩
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      | [_, _, _, _] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne


/-! ## 6. L2+ Tree Wrappers for the 4 Existing Wave-W0 Adapters (12/12 Full Coverage!) -/

theorem cosElim_pos_of_treeL2Plus (dihSlot : Fin 3) (negSign : Bool) (Lc0 : OxI.QR)
    (Ly : Fin 6 → OxI.QR) (remQ : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeL2Plus [mkCosElimAdapter dihSlot negSign Lc0 Ly remQ] guard symPairs root
      tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cosElimTarget dihSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ)) (qrToQ remQ :
        ℝ) x := by
  refine checkLpTreeL2Plus_single_sound (mkCosElimAdapter dihSlot negSign Lc0 Ly remQ) _ guard root
    ?_ ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkCosElimAdapter at h
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      unfold mkCosElimNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl |
        rfl <;> simp
      · exact vocab_appendAffine Ly 6 0 _ _ rfl nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlast
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
            subst hlast <;> simp
      · exact vocab_ups _ _ _ _ nd h
      · exact vocab_ups _ _ _ _ nd h
      · simp only [mks, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with
        rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | hlast
        · simp
        · cases negSign <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
            subst hlast <;> simp
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1
        v2 v3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _,
      _, _, _, _, _] |
      _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [mkCosElimAdapter] at hne

theorem cleanDeriv_pos_of_treeL2Plus (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : checkLpTreeL2Plus [mkCleanDerivAdapter slot negate aDih] guard symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := by
  refine checkLpTreeL2Plus_single_sound (mkCleanDerivAdapter slot negate aDih) _ guard root ?_ ?_
    symPairs tree hchk
  · intro _ _ nd h; unfold mkCleanDerivAdapter mkCleanDerivNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_xrr _ _ _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl
      <;> simp
    · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · cases negate
      · simp at h
      · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
  · intro _ _ _
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes slot negate aDih
    exact ⟨ff, fs, hf, fun x hx => hff x (hpos x hx)⟩

theorem dirtyDeriv_pos_of_treeL2Plus (kDirty : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCond root)
    (hchk : checkLpTreeL2Plus [mkDirtyDerivAdapter kDirty negate aDih] guard symPairs root tree =
      true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x := by
  refine checkLpTreeL2Plus_single_sound (mkDirtyDerivAdapter kDirty negate aDih) _ guard root ?_ ?_
    symPairs tree hchk
  · intro tag sqrts nd h; unfold mkDirtyDerivAdapter at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkDirtyDerivNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
      · exact vocab_lpDih _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · exact vocab_ups _ _ _ _ nd h
      · exact vocab_ups _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl <;>
        simp
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl
        <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · cases negate
        · simp at h
        · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro tag sqrts hne
    match sqrts with
    | [s0, s1, s2, s3] =>
      exact fold_mkDirtyDerivNodes hcond kDirty negate aDih tag s0 s1 s2 s3
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [mkDirtyDerivAdapter] at hne

theorem eulerTaum_pos_of_treeL2Plus (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCond root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeL2Plus [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  refine checkLpTreeL2Plus_single_sound (mkEulerTaumAdapter aDih c0 cy) _ guard root ?_ ?_ symPairs
    tree hchk
  · intro sig sqrts nd h; unfold mkEulerTaumAdapter at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkEulerTaumNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_lpDih _ _ _ nd h
      · exact vocab_lpDih _ _ _ nd h
      · exact vocab_lpDih _ _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        repeat' (rcases h with rfl | h; simp)
      · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro sig sqrts hne
    match sqrts with
    | [s0, s1, s2, s3] =>
      exact fold_mkEulerTaumNodes hcond hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkEulerTaumAdapter] at hne


end Kepler.Nli.Engines.LpCompact
