/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.CoreL2Plus — Zero-Mathlib L2+ Extension for `LpCompact`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.Core`
(pure `Init`, < 2 s / < 600 MB RSS). Does NOT modify `Core.lean` or any Wave W0 `.olean`.

Shared by BOTH:
- LP Waves W1/W2/W3 (84 open `nliLp*` debts)
- Rest+Tsk Waves W0–W3 (36 open `Rest + Tsk` debts, reusing `pCheckDualChol` & `disj`)

Contents:
1. Pure-`Int` a posteriori residual Dual-Shifted Cholesky verifier `pCheckDualChol`
   (`S_L = 2^48`, `pS = 2^96`, `lam1024 : Fin 6 → Nat` in units of `1/1024`),
   bit-for-bit identical to `lp_k2t_l2plus.c:p_check_dual_chol_exact`.
2. Linear guard `LpGuard` + `LpTreeL2Plus` (`k2t`, `quad`, `dualChol`, `disj`,
   `bisect`, `monoPin`, `concaveSplit`, `symPrune`, `guardPrune`) + `checkLpTreeL2Plus`
   and micro-batching composition lemmas.
3. Eight zero-Mathlib L2+ parametric DAG builders (ZERO new tag-7 constants!):
   - `mkRhazimCosNodes` (`rhazim_slot` via `negSinPoly11`)
   - `mkSolTanNodes` (`solY` via `cosPoly10` & `sinPoly9`, `useSq = true/false`)
   - `mkMOnlyNodes` (`-M'(x4) > 0`, pure polynomial)
   - `mkMuNodes` (cancellation-free `M/u` weighted unimodality)
   - `mkUy2Nodes` (cancellation-free `u/y4^2` weighted unimodality)
   - `mkCleanDerivLinNodes` (clean derivative + linear term `cLin`)
   - `mkPureConcNodes` (0-`atan` normalized `-g'' > 0`)
   - `mkSimplexConcNodes` (2-term cross-derivative simplex directional concavity)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.Core

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 qrMid qrRad boxSubB boxValidB
  boxSplitLeft boxSplitRight pPi2 pPi4 pCst6 mk2 mkc mks mk7)


/-! ## 1. Pure-`Int` A Posteriori Residual Dual-Shifted Cholesky (`pCheckDualChol`) -/

/-- `S_L = 2^48` (`S_L^2 = pS = 2^96`). -/
def cholSL : Int := 281474976710656

/-- Scale factor `2^86` so `(lam1024 i : Int) * cholLamScale / pS = lam1024 i / 1024`. -/
def cholLamScale : Int := 77371252455336267181195264

/-- Denominator `2 * pS^2 = 2^193`. -/
def cholTwoPS2 : Int := 2 * (pS : Int) * (pS : Int)

/-- Pure-`Init` 6-element `Nat` vector constructor for `lam1024` shifts. -/
def vec6Nat (a0 a1 a2 a3 a4 a5 : Nat) : Fin 6 → Nat :=
  vec6 a0 a1 a2 a3 a4 a5

/-- Active coordinate test: `0 < (wp i).n`. -/
def cholActive (wp : Fin 6 → PInt) (i : Fin 6) : Bool :=
  decide (0 < (wp i).n)

/-- Gradient midpoint `g0[i] = floor((g.lo + g.hi) / 2)`. -/
def cholG0 (root : PJet 6) (i : Fin 6) : Int :=
  pFloorDiv ((root.g i).lo.n + (root.g i).hi.n) 2

/-- Gradient half-width `rg[i] = max(g0 - g.lo, g.hi - g0)`. -/
def cholRg (root : PJet 6) (i : Fin 6) : Int :=
  let g := cholG0 root i
  max (g - (root.g i).lo.n) ((root.g i).hi.n - g)

/-- Off-diagonal Hessian midpoint `H0[i,j] = floor((e.lo + e.hi) / 2)`. -/
def cholHMid (root : PJet 6) (i j : Fin 6) : Int :=
  let e := pSymE root i j
  pFloorDiv (e.lo.n + e.hi.n) 2

/-- Off-diagonal Hessian half-width `rad[i,j] = max(H0 - e.lo, e.hi - H0)`. -/
def cholHRad (root : PJet 6) (i j : Fin 6) : Int :=
  let e := pSymE root i j
  let m := pFloorDiv (e.lo.n + e.hi.n) 2
  max (m - e.lo.n) (e.hi.n - m)

/-- Off-diagonal radius Gershgorin sum `∑_{j ≠ i, active j} ceil(rad[i,j] * w_j / w_i)`. -/
def cholOffRad (wp : Fin 6 → PInt) (root : PJet 6) (i : Fin 6) : Int :=
  (List.finRange 6).foldl (fun acc j =>
    if j == i || !cholActive wp j then acc
    else acc + pCeilDiv (cholHRad root i j * (wp j).n) (wp i).n) 0

/-- Symmetrized shifted Hessian matrix `A = H_eff + diag(lam)` at scale `pS = 2^96`. -/
def cholA (wp : Fin 6 → PInt) (root : PJet 6) (lam1024 : Fin 6 → Nat) (i j : Fin 6) : Int :=
  if !cholActive wp i || !cholActive wp j then 0
  else if i == j then
    (root.e i i).lo.n - cholOffRad wp root i + (lam1024 i : Int) * cholLamScale
  else
    cholHMid root i j

/-- Flat storage for fixed-point `LDL^T` witness (`L` at scale `2^48`, `D, y` at scale `2^96`). -/
structure DualCholWitness where
  /-- Diagonal coefficient 0 of the factorization witness. -/
  d0 : Int
  /-- Diagonal coefficient 1 of the factorization witness. -/
  d1 : Int
  /-- Diagonal coefficient 2 of the factorization witness. -/
  d2 : Int
  /-- Diagonal coefficient 3 of the factorization witness. -/
  d3 : Int
  /-- Diagonal coefficient 4 of the factorization witness. -/
  d4 : Int
  /-- Diagonal coefficient 5 of the factorization witness. -/
  d5 : Int
  /-- Strict lower-triangular factor entry at row 1, column 0. -/
  l10 : Int
  /-- Strict lower-triangular factor entry at row 2, column 0. -/
  l20 : Int
  /-- Strict lower-triangular factor entry at row 2, column 1. -/
  l21 : Int
  /-- Strict lower-triangular factor entry at row 3, column 0. -/
  l30 : Int
  /-- Strict lower-triangular factor entry at row 3, column 1. -/
  l31 : Int
  /-- Strict lower-triangular factor entry at row 3, column 2. -/
  l32 : Int
  /-- Strict lower-triangular factor entry at row 4, column 0. -/
  l40 : Int
  /-- Strict lower-triangular factor entry at row 4, column 1. -/
  l41 : Int
  /-- Strict lower-triangular factor entry at row 4, column 2. -/
  l42 : Int
  /-- Strict lower-triangular factor entry at row 4, column 3. -/
  l43 : Int
  /-- Strict lower-triangular factor entry at row 5, column 0. -/
  l50 : Int
  /-- Strict lower-triangular factor entry at row 5, column 1. -/
  l51 : Int
  /-- Strict lower-triangular factor entry at row 5, column 2. -/
  l52 : Int
  /-- Strict lower-triangular factor entry at row 5, column 3. -/
  l53 : Int
  /-- Strict lower-triangular factor entry at row 5, column 4. -/
  l54 : Int
  /-- y-coordinate component at index 0. -/
  y0 : Int
  /-- y-coordinate component at index 1. -/
  y1 : Int
  /-- y-coordinate component at index 2. -/
  y2 : Int
  /-- y-coordinate component at index 3. -/
  y3 : Int
  /-- y-coordinate component at index 4. -/
  y4 : Int
  /-- y-coordinate component at index 5. -/
  y5 : Int

/-- Read the diagonal coefficient at the specified index. -/
def DualCholWitness.getD (w : DualCholWitness) : Fin 6 → Int
  | ⟨0, _⟩ => w.d0 | ⟨1, _⟩ => w.d1 | ⟨2, _⟩ => w.d2
  | ⟨3, _⟩ => w.d3 | ⟨4, _⟩ => w.d4 | ⟨5, _⟩ => w.d5

/-- Read the dual coefficient at the specified index. -/
def DualCholWitness.getY (w : DualCholWitness) : Fin 6 → Int
  | ⟨0, _⟩ => w.y0 | ⟨1, _⟩ => w.y1 | ⟨2, _⟩ => w.y2
  | ⟨3, _⟩ => w.y3 | ⟨4, _⟩ => w.y4 | ⟨5, _⟩ => w.y5

/-- Read the lower-triangular factor at the specified row and column. -/
def DualCholWitness.getL (w : DualCholWitness) (i k : Fin 6) : Int :=
  if k == i then cholSL
  else match i.val, k.val with
    | 1, 0 => w.l10
    | 2, 0 => w.l20 | 2, 1 => w.l21
    | 3, 0 => w.l30 | 3, 1 => w.l31 | 3, 2 => w.l32
    | 4, 0 => w.l40 | 4, 1 => w.l41 | 4, 2 => w.l42 | 4, 3 => w.l43
    | 5, 0 => w.l50 | 5, 1 => w.l51 | 5, 2 => w.l52 | 5, 3 => w.l53 | 5, 4 => w.l54
    | _, _ => 0

/-- Straight-line 6D fixed-point `LDL^T` + forward-solve witness generator.
Matches `lp_k2t_l2plus.c:p_check_dual_chol_exact` Steps 2–3 bit-for-bit.
Soundness of `pCheckDualChol` does NOT depend on this function at all — only on
the a posteriori residual verifier `verifyDualCholWitness`. -/
def computeDualCholWitness (wp : Fin 6 → PInt) (root : PJet 6) (lam1024 : Fin 6 → Nat) :
    Option DualCholWitness :=
  let act0 := cholActive wp 0; let act1 := cholActive wp 1; let act2 := cholActive wp 2
  let act3 := cholActive wp 3; let act4 := cholActive wp 4; let act5 := cholActive wp 5
  let a00 := cholA wp root lam1024 0 0
  let a10 := cholA wp root lam1024 1 0; let a11 := cholA wp root lam1024 1 1
  let a20 := cholA wp root lam1024 2 0; let a21 := cholA wp root lam1024 2 1; let a22 := cholA wp root lam1024 2 2
  let a30 := cholA wp root lam1024 3 0; let a31 := cholA wp root lam1024 3 1; let a32 := cholA wp root lam1024 3 2; let a33 := cholA wp root lam1024 3 3
  let a40 := cholA wp root lam1024 4 0; let a41 := cholA wp root lam1024 4 1; let a42 := cholA wp root lam1024 4 2; let a43 := cholA wp root lam1024 4 3; let a44 := cholA wp root lam1024 4 4
  let a50 := cholA wp root lam1024 5 0; let a51 := cholA wp root lam1024 5 1; let a52 := cholA wp root lam1024 5 2; let a53 := cholA wp root lam1024 5 3; let a54 := cholA wp root lam1024 5 4; let a55 := cholA wp root lam1024 5 5
  let subTerm (a b d : Int) : Int := pFloorDiv (a * b * d) (pS : Int)
  -- Column j = 0
  let d0 := if act0 then a00 else 1
  if act0 && decide (d0 ≤ 0) then none else
  let l10 := if act0 && act1 then pFloorDiv (a10 * cholSL) d0 else 0
  let l20 := if act0 && act2 then pFloorDiv (a20 * cholSL) d0 else 0
  let l30 := if act0 && act3 then pFloorDiv (a30 * cholSL) d0 else 0
  let l40 := if act0 && act4 then pFloorDiv (a40 * cholSL) d0 else 0
  let l50 := if act0 && act5 then pFloorDiv (a50 * cholSL) d0 else 0
  -- Column j = 1
  let d1 := if act1 then a11 - (if act0 then subTerm l10 l10 d0 else 0) else 1
  if act1 && decide (d1 ≤ 0) then none else
  let l21 := if act1 && act2 then pFloorDiv ((a21 - (if act0 then subTerm l20 l10 d0 else 0)) * cholSL) d1 else 0
  let l31 := if act1 && act3 then pFloorDiv ((a31 - (if act0 then subTerm l30 l10 d0 else 0)) * cholSL) d1 else 0
  let l41 := if act1 && act4 then pFloorDiv ((a41 - (if act0 then subTerm l40 l10 d0 else 0)) * cholSL) d1 else 0
  let l51 := if act1 && act5 then pFloorDiv ((a51 - (if act0 then subTerm l50 l10 d0 else 0)) * cholSL) d1 else 0
  -- Column j = 2
  let d2 := if act2 then a22 - (if act0 then subTerm l20 l20 d0 else 0) - (if act1 then subTerm l21 l21 d1 else 0) else 1
  if act2 && decide (d2 ≤ 0) then none else
  let l32 := if act2 && act3 then pFloorDiv ((a32 - (if act0 then subTerm l30 l20 d0 else 0) - (if act1 then subTerm l31 l21 d1 else 0)) * cholSL) d2 else 0
  let l42 := if act2 && act4 then pFloorDiv ((a42 - (if act0 then subTerm l40 l20 d0 else 0) - (if act1 then subTerm l41 l21 d1 else 0)) * cholSL) d2 else 0
  let l52 := if act2 && act5 then pFloorDiv ((a52 - (if act0 then subTerm l50 l20 d0 else 0) - (if act1 then subTerm l51 l21 d1 else 0)) * cholSL) d2 else 0
  -- Column j = 3
  let d3 := if act3 then a33 - (if act0 then subTerm l30 l30 d0 else 0) - (if act1 then subTerm l31 l31 d1 else 0) - (if act2 then subTerm l32 l32 d2 else 0) else 1
  if act3 && decide (d3 ≤ 0) then none else
  let l43 := if act3 && act4 then pFloorDiv ((a43 - (if act0 then subTerm l40 l30 d0 else 0) - (if act1 then subTerm l41 l31 d1 else 0) - (if act2 then subTerm l42 l32 d2 else 0)) * cholSL) d3 else 0
  let l53 := if act3 && act5 then pFloorDiv ((a53 - (if act0 then subTerm l50 l30 d0 else 0) - (if act1 then subTerm l51 l31 d1 else 0) - (if act2 then subTerm l52 l32 d2 else 0)) * cholSL) d3 else 0
  -- Column j = 4
  let d4 := if act4 then a44 - (if act0 then subTerm l40 l40 d0 else 0) - (if act1 then subTerm l41 l41 d1 else 0) - (if act2 then subTerm l42 l42 d2 else 0) - (if act3 then subTerm l43 l43 d3 else 0) else 1
  if act4 && decide (d4 ≤ 0) then none else
  let l54 := if act4 && act5 then pFloorDiv ((a54 - (if act0 then subTerm l50 l40 d0 else 0) - (if act1 then subTerm l51 l41 d1 else 0) - (if act2 then subTerm l52 l42 d2 else 0) - (if act3 then subTerm l53 l43 d3 else 0)) * cholSL) d4 else 0
  -- Column j = 5
  let d5 := if act5 then a55 - (if act0 then subTerm l50 l50 d0 else 0) - (if act1 then subTerm l51 l51 d1 else 0) - (if act2 then subTerm l52 l52 d2 else 0) - (if act3 then subTerm l53 l53 d3 else 0) - (if act4 then subTerm l54 l54 d4 else 0) else 1
  if act5 && decide (d5 ≤ 0) then none else
  -- Forward solve `L y ≈ g0`
  let g0 := cholG0 root 0; let g1 := cholG0 root 1; let g2 := cholG0 root 2
  let g3 := cholG0 root 3; let g4 := cholG0 root 4; let g5 := cholG0 root 5
  let ly (l yv : Int) : Int := pFloorDiv (l * yv) cholSL
  let y0 := if act0 then g0 else 0
  let y1 := if act1 then g1 - (if act0 then ly l10 y0 else 0) else 0
  let y2 := if act2 then g2 - (if act0 then ly l20 y0 else 0) - (if act1 then ly l21 y1 else 0) else 0
  let y3 := if act3 then g3 - (if act0 then ly l30 y0 else 0) - (if act1 then ly l31 y1 else 0) - (if act2 then ly l32 y2 else 0) else 0
  let y4 := if act4 then g4 - (if act0 then ly l40 y0 else 0) - (if act1 then ly l41 y1 else 0) - (if act2 then ly l42 y2 else 0) - (if act3 then ly l43 y3 else 0) else 0
  let y5 := if act5 then g5 - (if act0 then ly l50 y0 else 0) - (if act1 then ly l51 y1 else 0) - (if act2 then ly l52 y2 else 0) - (if act3 then ly l53 y3 else 0) - (if act4 then ly l54 y4 else 0) else 0
  some ⟨d0, d1, d2, d3, d4, d5, l10, l20, l21, l30, l31, l32, l40, l41, l42, l43, l50, l51, l52, l53, l54, y0, y1, y2, y3, y4, y5⟩

/-- Per-coordinate linear residual cost (`pS`-scaled integer) for `verifyDualCholWitness`. -/
def cholCostLinCoord (wp : Fin 6 → PInt) (root : PJet 6)
    (L : Fin 6 → Fin 6 → Int) (y : Fin 6 → Int) (i : Fin 6) : Int :=
  if !cholActive wp i then 0
  else
    let sumLo := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && cholActive wp k then acc + pFloorDiv (L i k * y k) cholSL else acc) 0
    let sumHi := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && cholActive wp k then acc + pCeilDiv (L i k * y k) cholSL else acc) 0
    let g0i := cholG0 root i
    let gres := max 0 (max (g0i - sumLo) (sumHi - g0i))
    pCeilDiv ((gres + cholRg root i) * (wp i).n) (pS : Int)

/-- Per-coordinate matrix residual deficit `def[i] ≥ 0` (`pS`-scaled integer). -/
def cholDeficitCoord (wp : Fin 6 → PInt) (root : PJet 6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) : Int :=
  if !cholActive wp i then 0
  else
    let mHiDiag := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && cholActive wp k then acc + pCeilDiv (L i k * L i k * D k) (pS : Int) else acc) 0
    let mOff := (List.finRange 6).foldl (fun acc j =>
      if j == i || !cholActive wp j then acc
      else
        let kmax := min i.val j.val
        let sLo := (List.finRange 6).foldl (fun a k =>
          if k.val ≤ kmax && cholActive wp k then a + pFloorDiv (L i k * L j k * D k) (pS : Int) else a) 0
        let sHi := (List.finRange 6).foldl (fun a k =>
          if k.val ≤ kmax && cholActive wp k then a + pCeilDiv (L i k * L j k * D k) (pS : Int) else a) 0
        let aij := cholHMid root i j
        let r := max 0 (max (aij - sLo) (sHi - aij))
        acc + pCeilDiv (r * (wp j).n) (wp i).n) 0
    max 0 (mHiDiag + mOff - cholA wp root lam1024 i i)

/-- Per-coordinate shift + matrix-deficit cost (`pS`-scaled integer). -/
def cholCostShCoord (wp : Fin 6 → PInt) (root : PJet 6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) : Int :=
  if !cholActive wp i then 0
  else
    let defI := cholDeficitCoord wp root lam1024 L D i
    pCeilDiv (((lam1024 i : Int) * cholLamScale + defI) * (wp i).n * (wp i).n) cholTwoPS2

/-- Per-coordinate quadratic completing-the-square cost `ceil(y[i]^2 / (2 * D[i]))`. -/
def cholCostQCoord (wp : Fin 6 → PInt) (D y : Fin 6 → Int) (i : Fin 6) : Int :=
  if !cholActive wp i then 0
  else pCeilDiv (y i * y i) (2 * D i)

/-- Exact a posteriori residual verifier for ANY `(L, D, y)` witness!
Soundness (`verifyDualCholWitness_pos`) requires ONLY `sq_nonneg` + triangle inequality. -/
def verifyDualCholWitness (wp : Fin 6 → PInt) (root : PJet 6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D y : Fin 6 → Int) : Bool :=
  let dPos := (List.finRange 6).all (fun k => !cholActive wp k || decide (0 < D k))
  if !dPos then false
  else
    let totLin := (List.finRange 6).foldl (fun acc i => acc + cholCostLinCoord wp root L y i) 0
    let totSh := (List.finRange 6).foldl (fun acc i => acc + cholCostShCoord wp root lam1024 L D i) 0
    let totQ := (List.finRange 6).foldl (fun acc i => acc + cholCostQCoord wp D y i) 0
    decide (totLin + totSh + totQ < root.v.lo.n)

/-- Pure-`Int` Dual-Shifted Cholesky leaf positivity certificate (`S_L = 2^48`, `pS = 2^96`).
Bit-for-bit mirror of `lp_k2t_l2plus.c:p_check_dual_chol_exact`. -/
def pCheckDualChol (wp : Fin 6 → PInt) (root : PJet 6) (lam1024 : Fin 6 → Nat) : Bool :=
  match computeDualCholWitness wp root lam1024 with
  | none => false
  | some w => verifyDualCholWitness wp root lam1024 w.getL w.getD w.getY

/-! ## 2. Linear Guards & `LpTreeL2Plus` Cover Tree Checker -/

/-- Affine guard `c0 + ∑ cy_i * y_i > 0` pruning inactive regions (e.g. `6.25 - (y4+y5+y6) > 0`). -/
structure LpGuard where
  /-- Constant term of the affine guard. -/
  c0 : QR
  /-- Coefficients of the affine guard in edge-coordinate order. -/
  cy : Fin 6 → QR

/-- Exact rational interval `[lo_v, hi_v]` enclosing `g.c0 + ∑ g.cy i * y i` on box `b`. -/
def guardInterval (g : LpGuard) (b : CBox6) : QR × QR :=
  (List.finRange 6).foldl (fun (acc : QR × QR) (i : Fin 6) =>
    let c := g.cy i
    if 0 < c.n then (acc.1.add (c.mul (b.lo i)), acc.2.add (c.mul (b.hi i)))
    else if c.n < 0 then (acc.1.add (c.mul (b.hi i)), acc.2.add (c.mul (b.lo i)))
    else acc) (g.c0, g.c0)

/-- True when `0 < lo_v`, proving `g.c0 + ∑ g.cy i * y i > 0` everywhere on `b`. -/
def guardPrunedB (g : LpGuard) (b : CBox6) : Bool :=
  (⟨0, 0⟩ : QR).lt (guardInterval g b).1

/-- True when `hi_v ≤ 0`, proving `g.c0 + ∑ g.cy i * y i ≤ 0` everywhere on `b`. -/
def guardActiveB (g : LpGuard) (b : CBox6) : Bool :=
  (guardInterval g b).2.le ⟨0, 0⟩

/-- Safety check for `monoPin` under an optional linear guard: pinning coordinate `dim`
toward `lo` (`toHi=false`) or `hi` (`toHi=true`) must preserve `guardVal ≤ 0`. -/
def guardMonoSafeB (og : Option LpGuard) (b : CBox6) (dim : Fin 6) (toHi : Bool) : Bool :=
  match og with
  | none => true
  | some g =>
      guardActiveB g b ||
      (if toHi then decide ((g.cy dim).n ≤ 0) else decide (0 ≤ (g.cy dim).n))

/-- Safety check for `concaveSplit` under an optional linear guard. -/
def guardConcSafeB (og : Option LpGuard) (b : CBox6) (dim : Fin 6) : Bool :=
  match og with
  | none => true
  | some g => guardActiveB g b || ((g.cy dim).n == 0)

/-- Extended L2+ recursive cover tree supporting `k2t`, `quad`, `dualChol`, `disj`
(pointwise Fermat disjunctions), `bisect`, `monoPin`, `concaveSplit`, `symPrune`,
and `guardPrune`. -/
inductive LpTreeL2Plus where
  | k2t (tags : Nat) (sqrts : List QR) : LpTreeL2Plus
  | quad (tags : Nat) (sqrts : List QR) : LpTreeL2Plus
  | dualChol (tags : Nat) (sqrts : List QR) (lam : Fin 6 → Nat) : LpTreeL2Plus
  | disj (dagIdx : Nat) (leaf : LpTreeL2Plus) : LpTreeL2Plus
  | bisect (dim : Fin 6) (cut : QR) (l r : LpTreeL2Plus) : LpTreeL2Plus
  | monoPin (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) (child : LpTreeL2Plus) : LpTreeL2Plus
  | concaveSplit (dim : Fin 6) (tags : Nat) (sqrts : List QR) (loChild hiChild : LpTreeL2Plus) : LpTreeL2Plus
  | symPrune (a b : Fin 6) : LpTreeL2Plus
  | guardPrune : LpTreeL2Plus

/-- Pure-kernel leaf checker (`k2t` / `quad` / `dualChol`) for a single DAG builder `mkNodes`. -/
noncomputable def checkLpLeafL2Plus (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      if boxValidB cur.lo cur.hi then
        let wp := wpOfBox cur
        match pEvalRoot wp (mkLpCert cur (mkNodes tags sqrts)) with
        | some root => pSlackOk wp root
        | none => false
      else false
  | .quad tags sqrts =>
      if boxValidB cur.lo cur.hi then
        let wp := wpOfBox cur
        match pEvalRoot wp (mkLpCert cur (mkNodes tags sqrts)) with
        | some root => pCheckQuadCert wp root
        | none => false
      else false
  | .dualChol tags sqrts lam =>
      if boxValidB cur.lo cur.hi then
        let wp := wpOfBox cur
        match pEvalRoot wp (mkLpCert cur (mkNodes tags sqrts)) with
        | some root => pCheckDualChol wp root lam
        | none => false
      else false
  | _ => false

/-- Top-down pure-kernel L2+ cover tree verifier supporting single-DAG and multi-DAG
(`disj`) trees with optional linear `guard` and WLOG `symPairs`. -/
noncomputable def checkLpTreeL2Plus
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafL2Plus mk cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafL2Plus mk cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match mkDags[0]? with
      | some mk => checkLpLeafL2Plus mk cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match mkDags[dagIdx]? with
      | some mk => checkLpLeafL2Plus mk cur leaf
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkLpTreeL2Plus mkDags guard symPairs (boxSplitLeft cur dim cut) l &&
      checkLpTreeL2Plus mkDags guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match mkDags with
      | [mk] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStep mk cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkLpTreeL2Plus [mk] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match mkDags with
      | [mk] =>
          if guardConcSafeB guard cur dim && checkConcaveStep mk cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkLpTreeL2Plus [mk] guard nspLo (boxPinFace cur dim false) loChild &&
            checkLpTreeL2Plus [mk] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

/-! ### Micro-batching composition lemmas (pure `Init`, zero Mathlib) -/

theorem checkLpTreeL2Plus_bisect_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkLpTreeL2Plus mkDags guard symPairs bL l = true)
    (hr : checkLpTreeL2Plus mkDags guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeL2Plus mkDags guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkLpTreeL2Plus, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

/-! ## 3. Shared L2+ DAG Building Blocks (Bit-for-bit `lp_compact_l2plus_dags.py` mirror) -/

/-- Exact `d.scale(q, a)` block: `q = 1` -> `[]`; `q = -1` -> `[neg a]`; else `[mkc q, mul a c]`. -/
def scaleBlock (q : QR) (a base : Nat) : List (NNode 6) :=
  if q.n == Int.ofNat (q.d + 1) then []
  else if q.n == -Int.ofNat (q.d + 1) then [mk2 3 12 a]
  else [mkc q, mk2 4 a base]

/-- Result node index of `scaleBlock q a base`. -/
def scaleIdx (q : QR) (a base : Nat) : Nat :=
  if q.n == Int.ofNat (q.d + 1) then a
  else if q.n == -Int.ofNat (q.d + 1) then base
  else base + 1

/-- 18-node degree-11 Horner `-sin(t)` block matching `LpDag.neg_sin_poly11` bit-for-bit
(result at `base + 17`). -/
def negSinPoly11Block (tIdx base : Nat) : List (NNode 6) := [
  mk2 4 tIdx tIdx,             -- base+0: t2
  mkc ⟨1, 39916799⟩,           -- base+1: 1/11!
  mkc ⟨-1, 362879⟩,            -- base+2: -1/9!
  mk2 4 base (base+1),         -- base+3: t2 * (1/11!)
  mk2 2 (base+2) (base+3),     -- base+4
  mkc ⟨1, 5039⟩,               -- base+5: 1/7!
  mk2 4 base (base+4),         -- base+6
  mk2 2 (base+5) (base+6),     -- base+7
  mkc ⟨-1, 119⟩,               -- base+8: -1/5!
  mk2 4 base (base+7),         -- base+9
  mk2 2 (base+8) (base+9),     -- base+10
  mkc ⟨1, 5⟩,                  -- base+11: 1/3!
  mk2 4 base (base+10),        -- base+12
  mk2 2 (base+11) (base+12),   -- base+13
  mkc ⟨-1, 0⟩,                 -- base+14: -1
  mk2 4 base (base+13),        -- base+15
  mk2 2 (base+14) (base+15),   -- base+16
  mk2 4 tIdx (base+16)         -- base+17: negSinPoly11(t)
]

/-- 31-node degree-10 `cos(u)` and degree-9 `sin(u)` Horner block matching `mk_sol_tan_nodes`
bit-for-bit (`cos_u` at `base + 16`, `sin_u` at `base + 30`). -/
def cosSinPolyBlock (uIdx base : Nat) : List (NNode 6) := [
  mk2 4 uIdx uIdx,             -- base+0: u2
  mkc ⟨-1, 3628799⟩,           -- base+1: -1/10!
  mkc ⟨1, 40319⟩,              -- base+2: 1/8!
  mk2 4 base (base+1),         -- base+3
  mk2 2 (base+2) (base+3),     -- base+4
  mkc ⟨-1, 719⟩,               -- base+5: -1/6!
  mk2 4 base (base+4),         -- base+6
  mk2 2 (base+5) (base+6),     -- base+7
  mkc ⟨1, 23⟩,                 -- base+8: 1/4!
  mk2 4 base (base+7),         -- base+9
  mk2 2 (base+8) (base+9),     -- base+10
  mkc ⟨-1, 1⟩,                 -- base+11: -1/2
  mk2 4 base (base+10),        -- base+12
  mk2 2 (base+11) (base+12),   -- base+13
  mkc ⟨1, 0⟩,                  -- base+14: 1
  mk2 4 base (base+13),        -- base+15
  mk2 2 (base+14) (base+15),   -- base+16: cosPoly10(u)
  mkc ⟨1, 362879⟩,             -- base+17: 1/9!
  mkc ⟨-1, 5039⟩,              -- base+18: -1/7!
  mk2 4 base (base+17),        -- base+19
  mk2 2 (base+18) (base+19),   -- base+20
  mkc ⟨1, 119⟩,                -- base+21: 1/5!
  mk2 4 base (base+20),        -- base+22
  mk2 2 (base+21) (base+22),   -- base+23
  mkc ⟨-1, 5⟩,                 -- base+24: -1/3!
  mk2 4 base (base+23),        -- base+25
  mk2 2 (base+24) (base+25),   -- base+26
  mkc ⟨1, 0⟩,                  -- base+27: 1
  mk2 4 base (base+26),        -- base+28
  mk2 2 (base+27) (base+28),   -- base+29
  mk2 4 uIdx (base+29)         -- base+30: sinPoly9(u)
]

/-- 15-node `Delta` from `(x1, x2, x3, a1, a2, a3)` matching `_build_delta_from_a` bit-for-bit
(result at `base + 14`). -/
def deltaFromABlock (x1 x2 x3 a1 a2 a3 base : Nat) : List (NNode 6) := [
  mk2 4 x1 16,                 -- base+0: x1 * 4
  mk2 4 x2 x3,                 -- base+1: x2 * x3
  mk2 4 base (base+1),         -- base+2: p0 = 4*x1*x2*x3
  mk2 4 a1 a1,                 -- base+3: a1^2
  mk2 4 x1 (base+3),           -- base+4: x1*a1^2
  mk2 3 (base+2) (base+4),     -- base+5
  mk2 4 a2 a2,                 -- base+6: a2^2
  mk2 4 x2 (base+6),           -- base+7: x2*a2^2
  mk2 3 (base+5) (base+7),     -- base+8
  mk2 4 a3 a3,                 -- base+9: a3^2
  mk2 4 x3 (base+9),           -- base+10: x3*a3^2
  mk2 3 (base+8) (base+10),    -- base+11
  mk2 4 a1 a2,                 -- base+12: a1*a2
  mk2 4 (base+12) a3,          -- base+13: a1*a2*a3
  mk2 2 (base+11) (base+13)    -- base+14: Delta
]

/-- Output indices produced by `mMpBlock slot aDih` appended directly after `lpPreludeNodes` (`base = 24`). -/
structure MMpLayout where
  /-- Expression instructions for the shared M and M-prime calculation. -/
  nodes : List (NNode 6)
  /-- Instruction index of the first law-of-cosines numerator. -/
  a1 : Nat
  /-- Instruction index of the second law-of-cosines numerator. -/
  a2 : Nat
  /-- Instruction index of the third law-of-cosines numerator. -/
  a3 : Nat
  /-- Instruction index of the sum of squared edges. -/
  idxS : Nat
  /-- Instruction index of the second cyclic determinant derivative. -/
  d42 : Nat
  /-- Instruction index of the third cyclic determinant derivative. -/
  d43 : Nat
  /-- Instruction index of the U expression. -/
  u : Nat
  /-- Instruction index of the U-prime expression. -/
  up : Nat
  /-- Instruction index of the M expression. -/
  idxM : Nat
  /-- Instruction index of the M-prime expression. -/
  idxMp : Nat
  /-- First unallocated instruction index after this block. -/
  nextBase : Nat

/-- Shared `(a1, a2, a3, S, d4_2, d4_3, u, up, M, Mp)` block matching `_build_M_Mp_block`
bit-for-bit when appended at index 24 after `lpPreludeNodes`. -/
def mMpBlock (slot : Fin 3) (aDih : QR := ⟨0, 0⟩) : MMpLayout :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  -- 24..34: a1=25, a2=27, a3=29, S=34
  let bHead : List (NNode 6) := [
    mk2 2 x2 x3, mk2 3 24 x4,          -- 24, 25: a1
    mk2 2 x1 x3, mk2 3 26 x5,          -- 26, 27: a2
    mk2 2 x1 x2, mk2 3 28 x6,          -- 28, 29: a3
    mk2 2 x1 x2, mk2 2 30 x3,          -- 30, 31: x1+x2+x3
    mk2 2 x4 x5, mk2 2 32 x6,          -- 32, 33: x4+x5+x6
    mk2 2 31 33                        -- 34: S
  ]
  -- 35..43: d4_2 (43), 44..52: d4_3 (52)
  let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35
  let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44
  -- 53..57: u = 4*(x2*x3) - a1^2 (56), up = 2*a1 (57)
  let bU : List (NNode 6) := [
    mk2 4 x2 x3,          -- 53
    mk2 4 16 53,          -- 54: 4*(x2*x3)
    mk2 4 25 25,          -- 55: a1^2
    mk2 3 54 55,          -- 56: u
    mk2 4 14 25           -- 57: up = 2*a1
  ]
  -- 58..66: r1=60, r2=63, r3=66
  let br1 := rhoBlock i1 58
  let br2 := rhoBlock i2 61
  let br3 := rhoBlock i3 64
  -- Optional aDih adjustment (if aDih != 0)
  let (ba, e1, e2, e3, b) : List (NNode 6) × Nat × Nat × Nat × Nat :=
    if aDih.n == 0 then ([], 60, 63, 66, 67)
    else
      let r0 := if i1 == 0 then 60 else if i2 == 0 then 63 else 66
      ([mkc aDih, mk2 2 r0 67],
       if i1 == 0 then 68 else 60,
       if i2 == 0 then 68 else 63,
       if i3 == 0 then 68 else 66,
       69)
  -- b..b+29: c1_coef, e2y3, e3y2, M (b+17), Mp (b+29)
  let bMMp : List (NNode 6) := [
    mk2 4 i2 i3,               -- b+0: y2*y3
    mk2 4 i1 b,                -- b+1: y1*(y2*y3)
    mk2 4 e1 (b+1),            -- b+2: e1*(y1*(y2*y3))
    mk2 4 14 (b+2),            -- b+3: c1_coef = 2*(e1*(y1*(y2*y3)))
    mk2 4 e2 i3,               -- b+4: e2y3
    mk2 4 e3 i2,               -- b+5: e3y2
    mk2 4 (b+3) 56,            -- b+6: c1_coef * u
    mk2 4 43 25,               -- b+7: d4_2 * a1
    mk2 4 29 56,               -- b+8: a3 * u
    mk2 3 (b+7) (b+8),         -- b+9: d4_2*a1 - a3*u
    mk2 4 (b+4) (b+9),         -- b+10: e2y3 * (...)
    mk2 4 52 25,               -- b+11: d4_3 * a1
    mk2 4 27 56,               -- b+12: a2 * u
    mk2 3 (b+11) (b+12),       -- b+13: d4_3*a1 - a2*u
    mk2 4 (b+5) (b+13),        -- b+14: e3y2 * (...)
    mk2 2 (b+10) (b+14),       -- b+15
    mk2 2 (b+6) (b+15),        -- b+16: M
    mk2 4 (b+3) 57,            -- b+17: c1_coef * up
    mk2 4 29 25,               -- b+18: a3 * a1
    mk2 2 (b+18) 43,           -- b+19: a3*a1 + d4_2
    mk2 4 (b+4) (b+19),        -- b+20: e2y3 * (...)
    mk2 3 (b+17) (b+20),       -- b+21
    mk2 4 27 25,               -- b+22: a2 * a1
    mk2 2 (b+22) 52,           -- b+23: a2*a1 + d4_3
    mk2 4 (b+5) (b+23),        -- b+24: e3y2 * (...)
    mk2 3 (b+21) (b+24)        -- b+25: Mp
  ]
  { nodes := bHead ++ bd42 ++ bd43 ++ bU ++ br1 ++ br2 ++ br3 ++ ba ++ bMMp
    a1 := 25, a2 := 27, a3 := 29, idxS := 34, d42 := 43, d43 := 52,
    u := 56, up := 57, idxM := b + 16, idxMp := b + 25, nextBase := b + 26 }

/-! ## 4. The 8 New Parametric L2+ DAG Builders (ZERO New Tag-7 Constants!) -/

/-- L2+ DAG Builder 1: `mkRhazimCosNodes` (0-`atan`, 0-`Delta`, uses `negSinPoly11`). -/
def mkRhazimCosNodes (rhSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (u0 u1 u2 u3 v0 v1 v2 v3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm rhSlot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                         -- 0..23
  let bL0 : List (NNode 6) := [mkc Lc0]            -- 24: Lc0
  let bLAff := appendAffineTerms Ly 0 24 25
  let idxL := 24 + bLAff.length
  let b0 := 25 + bLAff.length
  let bRho := rhoBlock i1 b0                       -- b0..b0+2, rho = b0+2
  let bT : List (NNode 6) := [
    mk2 5 (b0+2) 0,            -- b0+3: inv(rho)
    mk2 4 idxL (b0+3),         -- b0+4: L / rho
    mk2 3 (b0+4) 17            -- b0+5: t = L/rho - pi/2
  ]
  let tIdx := b0 + 5
  let b1 := b0 + 6
  let bPoly := negSinPoly11Block tIdx b1           -- b1..b1+17, ns = b1+17
  let bCos : List (NNode 6) := [
    mkc remQ,                                      -- b1+18: remQ
    if negSign then mk2 2 (b1+17) (b1+18) else mk2 3 (b1+17) (b1+18) -- b1+19: cos_bnd
  ]
  let cosIdx := b1 + 19
  let b2 := b1 + 20
  let bu1 := upsBlock x1 x2 x6 b2;        let u1Idx := b2 + 5
  let bu2 := upsBlock x1 x3 x5 (b2 + 6);  let u2Idx := b2 + 11
  let b3 := b2 + 12
  let bSu : List (NNode 6) := [
    mks u1Idx u0 u1 u2 u3,     -- b3+0: sqrt(u1)
    mks u2Idx v0 v1 v2 v3,     -- b3+1: sqrt(u2)
    mk2 4 b3 (b3+1)            -- b3+2: su
  ]
  let suIdx := b3 + 2
  let b4 := b3 + 3
  let bS : List (NNode 6) := [
    mk2 2 6 7,                 -- b4+0
    mk2 2 b4 8,                -- b4+1
    mk2 2 9 10,                -- b4+2
    mk2 2 (b4+2) 11,           -- b4+3
    mk2 2 (b4+1) (b4+3)        -- b4+4: S
  ]
  let idxS := b4 + 4
  let b5 := b4 + 5
  let bd4 := d4Block x1 x2 x3 x4 x5 x6 idxS b5
  let d4Idx := b5 + 8
  let b6 := b5 + 9
  let bRoot : List (NNode 6) := [
    mk2 4 cosIdx suIdx,        -- b6+0: prod
    if negSign then mk2 3 d4Idx b6 else mk2 3 b6 d4Idx -- b6+1: root
  ]
  p0 ++ bL0 ++ bLAff ++ bRho ++ bT ++ bPoly ++ bCos ++ bu1 ++ bu2 ++ bSu ++ bS ++ bd4 ++ bRoot

/-- L2+ DAG Builder 2: `mkSolTanNodes` (0-`atan`, 0-`inv`, `cosPoly10` & `sinPoly9` around `0`).
When `useSq = true`, `sqrts` is ignored (0 `sqrt` nodes); when `useSq = false`, uses `s0..s3`. -/
def mkSolTanNodes (negSign useSq : Bool) (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                         -- 0..23
  let bU0 : List (NNode 6) := [mkc uc0]            -- 24: uc0
  let bUAff := appendAffineTerms uy 0 24 25
  let uIdx := 24 + bUAff.length
  let b := 25 + bUAff.length
  let bCS := cosSinPolyBlock uIdx b                -- b..b+30, cos=b+16, sin=b+30
  let cosIdx := b + 16; let sinIdx := b + 30
  let b1 := b + 31
  -- b1..b1+5: a1=b1+1, a2=b1+3, a3=b1+5
  let bA : List (NNode 6) := [
    mk2 2 7 8, mk2 3 b1 9,          -- b1+0, b1+1: a1
    mk2 2 6 8, mk2 3 (b1+2) 10,     -- b1+2, b1+3: a2
    mk2 2 6 7, mk2 3 (b1+4) 11      -- b1+4, b1+5: a3
  ]
  let b2 := b1 + 6
  let bDel := deltaFromABlock 6 7 8 (b1+1) (b1+3) (b1+5) b2  -- b2..b2+14, delta=b2+14
  let delIdx := b2 + 14
  let b3 := b2 + 15
  -- b3..b3+9: two_ea = b3+8, rq = b3+9
  let bEA : List (NNode 6) := [
    mk2 4 1 2,                      -- b3+0: y1*y2
    mk2 4 0 b3,                     -- b3+1: y0*(y1*y2)
    mk2 4 (b3+1) 14,                -- b3+2: 2*y0*y1*y2
    mk2 4 0 (b1+1),                 -- b3+3: y0*a1
    mk2 4 1 (b1+3),                 -- b3+4: y1*a2
    mk2 2 (b3+3) (b3+4),            -- b3+5
    mk2 4 2 (b1+5),                 -- b3+6: y2*a3
    mk2 2 (b3+5) (b3+6),            -- b3+7
    mk2 2 (b3+2) (b3+7),            -- b3+8: two_ea
    mkc remQ                        -- b3+9: remQ
  ]
  let eaIdx := b3 + 8; let rqIdx := b3 + 9
  let b4 := b3 + 10
  let bTail : List (NNode 6) :=
    if useSq then
      if !negSign then [
        mk2 4 eaIdx eaIdx,          -- b4+0: ea2
        mk2 3 cosIdx rqIdx,         -- b4+1: cl = cos_u - rem
        mk2 2 sinIdx rqIdx,         -- b4+2: su = sin_u + rem
        mk2 4 (b4+1) (b4+1),        -- b4+3: cl^2
        mk2 4 delIdx (b4+3),        -- b4+4: delta * cl^2
        mk2 4 (b4+2) (b4+2),        -- b4+5: su^2
        mk2 4 b4 (b4+5),            -- b4+6: ea2 * su^2
        mk2 3 (b4+4) (b4+6)         -- b4+7: root
      ] else [
        mk2 4 eaIdx eaIdx,          -- b4+0: ea2
        mk2 2 cosIdx rqIdx,         -- b4+1: cu = cos_u + rem
        mk2 3 sinIdx rqIdx,         -- b4+2: sl = sin_u - rem
        mk2 4 (b4+2) (b4+2),        -- b4+3: sl^2
        mk2 4 b4 (b4+3),            -- b4+4: ea2 * sl^2
        mk2 4 (b4+1) (b4+1),        -- b4+5: cu^2
        mk2 4 delIdx (b4+5),        -- b4+6: delta * cu^2
        mk2 3 (b4+4) (b4+6)         -- b4+7: root
      ]
    else
      if !negSign then [
        mks delIdx s0 s1 s2 s3,     -- b4+0: sd = sqrt(delta)
        mk2 3 cosIdx rqIdx,         -- b4+1: cl
        mk2 2 sinIdx rqIdx,         -- b4+2: su
        mk2 4 b4 (b4+1),            -- b4+3: sd * cl
        mk2 4 eaIdx (b4+2),         -- b4+4: two_ea * su
        mk2 3 (b4+3) (b4+4)         -- b4+5: root
      ] else [
        mks delIdx s0 s1 s2 s3,     -- b4+0: sd = sqrt(delta)
        mk2 2 cosIdx rqIdx,         -- b4+1: cu
        mk2 3 sinIdx rqIdx,         -- b4+2: sl
        mk2 4 eaIdx (b4+2),         -- b4+3: two_ea * sl
        mk2 4 b4 (b4+1),            -- b4+4: sd * cu
        mk2 3 (b4+3) (b4+4)         -- b4+5: root
      ]
  p0 ++ bU0 ++ bUAff ++ bCS ++ bA ++ bDel ++ bEA ++ bTail

/-- L2+ DAG Builder 3: `mkMOnlyNodes` (`-M'(x4) > 0`, pure polynomial, 0-Delta, 0-u, 0-inv, 0-sqrt). -/
def mkMOnlyNodes (slot : Fin 3) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                         -- 0..23
  let bHead : List (NNode 6) := [
    mk2 2 x2 x3, mk2 3 24 x4,          -- 24, 25: a1
    mk2 2 x1 x3, mk2 3 26 x5,          -- 26, 27: a2
    mk2 2 x1 x2, mk2 3 28 x6,          -- 28, 29: a3
    mk2 2 x1 x2, mk2 2 30 x3,          -- 30, 31
    mk2 2 x4 x5, mk2 2 32 x6,          -- 32, 33
    mk2 2 31 33                        -- 34: S
  ]
  let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35      -- 35..43, d4_2 = 43
  let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44      -- 44..52, d4_3 = 52
  let bUp : List (NNode 6) := [mk2 4 14 25]        -- 53: up = 2*a1
  let br1 := rhoBlock i1 54                        -- 54..56, e1 = 56
  let br2 := rhoBlock i2 57                        -- 57..59, e2 = 59
  let br3 := rhoBlock i3 60                        -- 60..62, e3 = 62
  let bTail : List (NNode 6) := [
    mk2 4 i2 i3,               -- 63: y2*y3
    mk2 4 i1 63,               -- 64: y1*(y2*y3)
    mk2 4 56 64,               -- 65: e1*(y1*y2*y3)
    mk2 4 14 65,               -- 66: c1_coef
    mk2 4 66 53,               -- 67: c1_coef * up
    mk2 4 59 i3,               -- 68: e2*y3
    mk2 4 29 25,               -- 69: a3*a1
    mk2 2 69 43,               -- 70: a3*a1 + d4_2
    mk2 4 68 70,               -- 71
    mk2 3 67 71,               -- 72
    mk2 4 62 i2,               -- 73: e3*y2
    mk2 4 27 25,               -- 74: a2*a1
    mk2 2 74 52,               -- 75: a2*a1 + d4_3
    mk2 4 73 75,               -- 76
    mk2 3 72 76,               -- 77: Mp
    mk2 3 12 77                -- 78: -Mp
  ]
  p0 ++ bHead ++ bd42 ++ bd43 ++ bUp ++ br1 ++ br2 ++ br3 ++ bTail

/-- L2+ DAG Builder 4: `mkMuNodes` (cancellation-free `M/u` weighted unimodality).
- `cLin = 0`: pure polynomial `M*u' - M'*u > 0` (0-Delta, 0-inv, 0-sqrt)
- `cLin ≠ 0`: `2*(M*u' - M'*u)/u + cLin * y2*y3*u*(Delta - x4*Delta')/(y4^3 * sqrt(Delta)) > 0`. -/
def mkMuNodes (slot : Fin 3) (cLin : QR) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, _, _) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3; let x4 := 6 + i4
  let p0 := lpPreludeNodes
  let m := mMpBlock slot ⟨0, 0⟩
  let b := m.nextBase
  -- b..b+2: mu_num = M*up - Mp*u (b+2)
  let bMuNum : List (NNode 6) := [
    mk2 4 m.idxM m.up,         -- b+0: M*up
    mk2 4 m.idxMp m.u,         -- b+1: Mp*u
    mk2 3 b (b+1)              -- b+2: mu_num
  ]
  if cLin.n == 0 then
    p0 ++ m.nodes ++ bMuNum
  else
    let b1 := b + 3
    let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b1   -- b1..b1+14, D = b1+14
    let delIdx := b1 + 14
    let b2 := b1 + 15
    -- b2..b2+29: Dm, sD, y4_3, lhs, rhs_raw
    let bDm : List (NNode 6) := [
      mk2 3 x2 x3,             -- b2+0: x2m3
      mk2 2 x2 x3,             -- b2+1: x2p3
      mk2 4 x4 x4,             -- b2+2: x4^2
      mk2 4 b2 b2,             -- b2+3: x2m3^2
      mk2 3 (b2+2) (b2+3),     -- b2+4: x4^2 - x2m3^2
      mk2 4 x1 (b2+4),         -- b2+5: x1*(x4^2 - x2m3^2)
      mk2 4 m.a2 m.a2,         -- b2+6: a2^2
      mk2 4 x2 (b2+6),         -- b2+7: x2*a2^2
      mk2 3 (b2+5) (b2+7),     -- b2+8
      mk2 4 m.a3 m.a3,         -- b2+9: a3^2
      mk2 4 x3 (b2+9),         -- b2+10: x3*a3^2
      mk2 3 (b2+8) (b2+10),    -- b2+11
      mk2 4 m.a2 m.a3,         -- b2+12: a2*a3
      mk2 4 (b2+1) (b2+12),    -- b2+13: x2p3*(a2*a3)
      mk2 2 (b2+11) (b2+13),   -- b2+14: Dm = Delta - x4*Delta'
      mks delIdx s0 s1 s2 s3,  -- b2+15: sD = sqrt(D)
      mk2 4 i4 x4,             -- b2+16: y4_3 = y4*x4
      mk2 4 14 (b+2),          -- b2+17: 2*mu_num
      mk2 5 m.u 0,             -- b2+18: inv(u)
      mk2 4 (b2+17) (b2+18),   -- b2+19: lhs = 2*mu_num / u
      mk2 4 i2 i3,             -- b2+20: y2*y3
      mk2 4 (b2+20) m.u,       -- b2+21: (y2*y3)*u
      mk2 4 (b2+16) (b2+15),   -- b2+22: y4_3 * sD
      mk2 5 (b2+22) 0,         -- b2+23: inv(y4_3 * sD)
      mk2 4 (b2+14) (b2+23),   -- b2+24: Dm / (y4_3 * sD)
      mk2 4 (b2+21) (b2+24)    -- b2+25: rhs_raw
    ]
    let lhsIdx := b2 + 19; let rhsRaw := b2 + 25
    let b3 := b2 + 26
    let bSc := scaleBlock cLin rhsRaw b3
    let rhsIdx := scaleIdx cLin rhsRaw b3
    p0 ++ m.nodes ++ bMuNum ++ bDel ++ bDm ++ bSc ++ [mk2 2 lhsIdx rhsIdx]

/-- L2+ DAG Builder 5: `mkUy2Nodes` (cancellation-free `u/y4^2` weighted unimodality). -/
def mkUy2Nodes (slot : Fin 3) (cLin : QR) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes
  let m := mMpBlock slot ⟨0, 0⟩
  let b := m.nextBase
  let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b      -- b..b+14, D = b+14
  let delIdx := b + 14
  let b1 := b + 15
  let bDp := d4Block x1 x2 x3 x4 x5 x6 m.idxS b1             -- b1..b1+8, Dp = b1+8
  let dpIdx := b1 + 8
  let b2 := b1 + 9
  let bCore : List (NNode 6) := [
    mk2 5 delIdx 0,            -- b2+0: inv(D)
    mk2 4 dpIdx b2,            -- b2+1: Dp / D
    mk2 4 x4 (b2+1),           -- b2+2: x4 * (Dp / D)
    mk2 2 13 (b2+2),           -- b2+3: m_coef = 1 + x4*Dp/D
    mk2 4 m.idxM (b2+3),       -- b2+4: M * m_coef
    mk2 4 14 x4,               -- b2+5: 2 * x4
    mk2 4 (b2+5) m.idxMp,      -- b2+6: (2*x4) * Mp
    mk2 3 (b2+4) (b2+6)        -- b2+7: res
  ]
  let resIdx := b2 + 7
  if cLin.n == 0 then
    p0 ++ m.nodes ++ bDel ++ bDp ++ bCore
  else
    let b3 := b2 + 8
    let bCT : List (NNode 6) := [
      mk2 3 x2 x3,             -- b3+0: x2m3
      mk2 4 x4 x4,             -- b3+1: x4^2
      mk2 4 b3 b3,             -- b3+2: x2m3^2
      mk2 3 (b3+1) (b3+2),     -- b3+3: diff_sq
      mks delIdx s0 s1 s2 s3,  -- b3+4: sD
      mk2 4 i2 i3,             -- b3+5: y2*y3
      mk2 5 i4 0,              -- b3+6: inv(y4)
      mk2 4 (b3+3) (b3+6),     -- b3+7: diff_sq / y4
      mk2 4 (b3+5) (b3+7),     -- b3+8: (y2*y3)*(diff_sq/y4)
      mk2 4 (b3+8) (b3+4)      -- b3+9: c_raw
    ]
    let cRaw := b3 + 9
    let b4 := b3 + 10
    -- Exact `2 * cLin`: reduce `(2*n)/(d+1)` if `(d+1)` is even so `2 * (-1/2) = -1` matches `scaleBlock`!
    let twoCLin : QR :=
      if (cLin.d + 1) % 2 == 0 then ⟨cLin.n, (cLin.d + 1) / 2 - 1⟩
      else ⟨2 * cLin.n, cLin.d⟩
    let bSc := scaleBlock twoCLin cRaw b4
    let cTerm := scaleIdx twoCLin cRaw b4
    p0 ++ m.nodes ++ bDel ++ bDp ++ bCore ++ bCT ++ bSc ++ [mk2 2 resIdx cTerm]

/-- L2+ DAG Builder 6: `mkCleanDerivLinNodes` (`±(y4*M + cLin*y2*y3*u*sqrt(Delta))`). -/
def mkCleanDerivLinNodes (slot : Fin 3) (negate : Bool) (cLin aDih : QR)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, _, _) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let p0 := lpPreludeNodes
  let m := mMpBlock slot aDih
  if cLin.n == 0 then
    let tail := if negate then [mk2 3 12 m.idxM] else []
    p0 ++ m.nodes ++ tail
  else
    let b := m.nextBase
    let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b    -- b..b+14, D = b+14
    let delIdx := b + 14
    let b1 := b + 15
    let bMid : List (NNode 6) := [
      mks delIdx s0 s1 s2 s3,  -- b1+0: sD
      mk2 4 i4 m.idxM,         -- b1+1: y4 * M
      mk2 4 i2 i3,             -- b1+2: y2 * y3
      mk2 4 (b1+2) m.u,        -- b1+3: (y2*y3)*u
      mk2 4 (b1+3) b1          -- b1+4: (y2*y3*u)*sD
    ]
    let y4M := b1 + 1; let cRaw := b1 + 4
    let b2 := b1 + 5
    let bSc := scaleBlock cLin cRaw b2
    let cTerm := scaleIdx cLin cRaw b2
    let resIdx := b2 + bSc.length
    let bAdd : List (NNode 6) := [mk2 2 y4M cTerm]
    let tail : List (NNode 6) := if negate then [mk2 3 12 resIdx] else []
    p0 ++ m.nodes ++ bDel ++ bMid ++ bSc ++ bAdd ++ tail

/-- L2+ DAG Builder 7: `mkPureConcNodes` (`M*(x4*(2*u'/u + Delta'/Delta) - 1) - 2*x4*M'`). -/
def mkPureConcNodes (slot : Fin 3) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes
  let m := mMpBlock slot ⟨0, 0⟩
  let b := m.nextBase
  let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b      -- b..b+14, D = b+14
  let delIdx := b + 14
  let b1 := b + 15
  let bDp := d4Block x1 x2 x3 x4 x5 x6 m.idxS b1             -- b1..b1+8, Dp = b1+8
  let dpIdx := b1 + 8
  let b2 := b1 + 9
  let bTail : List (NNode 6) := [
    mk2 4 14 m.up,             -- b2+0: 2*up
    mk2 5 m.u 0,               -- b2+1: inv(u)
    mk2 4 b2 (b2+1),           -- b2+2: 2*up/u
    mk2 5 delIdx 0,            -- b2+3: inv(D)
    mk2 4 dpIdx (b2+3),        -- b2+4: Dp/D
    mk2 2 (b2+2) (b2+4),       -- b2+5: 2*up/u + Dp/D
    mk2 4 x4 (b2+5),           -- b2+6: x4*(...)
    mk2 3 (b2+6) 13,           -- b2+7: coef = x4*(...) - 1
    mk2 4 m.idxM (b2+7),       -- b2+8: M*coef
    mk2 4 14 x4,               -- b2+9: 2*x4
    mk2 4 (b2+9) m.idxMp,      -- b2+10: 2*x4*Mp
    mk2 3 (b2+8) (b2+10)       -- b2+11: root
  ]
  p0 ++ m.nodes ++ bDel ++ bDp ++ bTail

/-- L2+ DAG Builder 8: `mkSimplexConcNodes` (0-`atan`, 0-`sqrt` simplex directional concavity
on `y4 = 25/4 - y5 - y6`, matching `mk_simplex_conc_nodes` bit-for-bit). -/
def mkSimplexConcNodes : List (NNode 6) :=
  let p0 := lpPreludeNodes                         -- 0..23
  -- 24..33: y4_sub = 26, x4_sub = 27, a1 = 29, a2 = 31, a3 = 33
  let bInit : List (NNode 6) := [
    mkc ⟨25, 3⟩,               -- 24: 25/4
    mk2 3 24 4,                -- 25: 25/4 - y5
    mk2 3 25 5,                -- 26: y4_sub
    mk2 4 26 26,               -- 27: x4_sub
    mk2 2 7 8, mk2 3 28 27,    -- 28, 29: a1 = x2+x3-x4_sub
    mk2 2 6 8, mk2 3 30 10,    -- 30, 31: a2 = x1+x3-x5
    mk2 2 6 7, mk2 3 32 11     -- 32, 33: a3 = x1+x2-x6
  ]
  -- 34..48: D = 48
  let bDel := deltaFromABlock 6 7 8 29 31 33 34
  -- 49..54: invD = 49, S = 54
  let bS : List (NNode 6) := [
    mk2 5 48 0,                -- 49: invD
    mk2 2 6 7,                 -- 50: x1+x2
    mk2 2 50 8,                -- 51: x1+x2+x3
    mk2 2 27 10,               -- 52: x4_sub+x5
    mk2 2 52 11,               -- 53: x4_sub+x5+x6
    mk2 2 51 53                -- 54: S
  ]
  -- 55..63: d4_1=63, 64..72: d4_2=72, 73..81: d4_3=81
  let bd41 := d4Block 6 7 8 27 10 11 54 55
  let bd42 := d4Block 7 8 6 10 11 27 54 64
  let bd43 := d4Block 8 6 7 11 27 10 54 73
  -- 82..90: e1=84, e2=87, e3=90
  let br1 := rhoBlock 0 82
  let br2 := rhoBlock 1 85
  let br3 := rhoBlock 2 88
  -- 91..157: u4, M4, Mp4, dM4_dx5, t44_num, t45_num, t44_45 (= 157)
  let bPart4 : List (NNode 6) := [
    mk2 4 7 8,                 -- 91: x2*x3
    mk2 4 16 91,               -- 92: 4*(x2*x3)
    mk2 4 29 29,               -- 93: a1^2
    mk2 3 92 93,               -- 94: u4
    mk2 4 14 29,               -- 95: up4 = 2*a1
    mk2 5 94 0,                -- 96: inv_u4
    mk2 4 1 2,                 -- 97: y2*y3
    mk2 4 0 97,                -- 98: y1*(y2*y3)
    mk2 4 84 98,               -- 99: e1*(y1*y2*y3)
    mk2 4 14 99,               -- 100: c1_4
    mk2 4 100 94,              -- 101: c1_4 * u4
    mk2 4 87 2,                -- 102: e2*y3
    mk2 4 72 29,               -- 103: d4_2 * a1
    mk2 4 33 94,               -- 104: a3 * u4
    mk2 3 103 104,             -- 105
    mk2 4 102 105,             -- 106
    mk2 4 90 1,                -- 107: e3*y2
    mk2 4 81 29,               -- 108: d4_3 * a1
    mk2 4 31 94,               -- 109: a2 * u4
    mk2 3 108 109,             -- 110
    mk2 4 107 110,             -- 111
    mk2 2 106 111,             -- 112
    mk2 2 101 112,             -- 113: M4
    mk2 4 100 95,              -- 114: c1_4 * up4
    mk2 4 87 2,                -- 115: e2*y3
    mk2 4 33 29,               -- 116: a3*a1
    mk2 2 116 72,              -- 117: a3*a1 + d4_2
    mk2 4 115 117,             -- 118
    mk2 3 114 118,             -- 119
    mk2 4 90 1,                -- 120: e3*y2
    mk2 4 31 29,               -- 121: a2*a1
    mk2 2 121 81,              -- 122: a2*a1 + d4_3
    mk2 4 120 122,             -- 123
    mk2 3 119 123,             -- 124: Mp4
    mk2 4 7 2,                 -- 125: x2*y3
    mk2 4 14 125,              -- 126: 2*(x2*y3)
    mk2 4 1 2,                 -- 127: y2*y3
    mk2 4 90 127,              -- 128: e3*(y2*y3)
    mk2 4 14 128,              -- 129: 2*(e3*(y2*y3))
    mk2 4 87 29,               -- 130: e2*a1
    mk2 3 129 130,             -- 131
    mk2 4 126 131,             -- 132: dM4_dx5
    mk2 4 14 95,               -- 133: 2*up4
    mk2 4 133 96,              -- 134: 2*up4/u4
    mk2 4 63 49,               -- 135: d4_1/D
    mk2 2 134 135,             -- 136
    mk2 4 27 136,              -- 137: x4*(...)
    mk2 3 137 13,              -- 138: x4*(...) - 1
    mk2 4 113 138,             -- 139: M4*(...)
    mk2 4 14 27,               -- 140: 2*x4
    mk2 4 140 124,             -- 141: 2*x4*Mp4
    mk2 3 139 141,             -- 142: t44_num
    mk2 4 26 4,                -- 143: y4*y5
    mk2 4 16 143,              -- 144: 4*(y4*y5)
    mk2 4 72 49,               -- 145: d4_2/D
    mk2 4 113 145,             -- 146: M4*(d4_2/D)
    mkc ⟨1, 1⟩,                -- 147: 1/2
    mk2 4 146 147,             -- 148: (M4*d4_2/D)*(1/2)
    mk2 3 132 148,             -- 149: dM4_dx5 - 1/2*M4*d4_2/D
    mk2 4 144 149,             -- 150: t45_num
    mk2 2 142 150,             -- 151: t44_num + t45_num
    mk2 4 1 94,                -- 152: y2*u4
    mk2 5 152 0,               -- 153: inv(y2*u4)
    mk2 4 151 153              -- 154: t44_45
  ]
  -- 155..204: u5, M5, Mp5, t55_num, t55, root (= 203)
  let bPart5 : List (NNode 6) := [
    mk2 4 8 6,                 -- 155: x3*x1
    mk2 4 16 155,              -- 156: 4*(x3*x1)
    mk2 4 31 31,               -- 157: a2^2
    mk2 3 156 157,             -- 158: u5
    mk2 4 14 31,               -- 159: up5 = 2*a2
    mk2 5 158 0,               -- 160: inv_u5
    mk2 4 2 0,                 -- 161: y3*y1
    mk2 4 1 161,               -- 162: y2*(y3*y1)
    mk2 4 87 162,              -- 163: e2*(y2*y3*y1)
    mk2 4 14 163,              -- 164: c1_5
    mk2 4 164 158,             -- 165: c1_5 * u5
    mk2 4 90 0,                -- 166: e3*y1
    mk2 4 81 31,               -- 167: d4_3 * a2
    mk2 4 29 158,              -- 168: a1 * u5
    mk2 3 167 168,             -- 169
    mk2 4 166 169,             -- 170
    mk2 4 84 2,                -- 171: e1*y3
    mk2 4 63 31,               -- 172: d4_1 * a2
    mk2 4 33 158,              -- 173: a3 * u5
    mk2 3 172 173,             -- 174
    mk2 4 171 174,             -- 175
    mk2 2 170 175,             -- 176
    mk2 2 165 176,             -- 177: M5
    mk2 4 164 159,             -- 178: c1_5 * up5
    mk2 4 90 0,                -- 179: e3*y1
    mk2 4 29 31,               -- 180: a1*a2
    mk2 2 180 81,              -- 181: a1*a2 + d4_3
    mk2 4 179 181,             -- 182
    mk2 3 178 182,             -- 183
    mk2 4 84 2,                -- 184: e1*y3
    mk2 4 33 31,               -- 185: a3*a2
    mk2 2 185 63,              -- 186: a3*a2 + d4_1
    mk2 4 184 186,             -- 187
    mk2 3 183 187,             -- 188: Mp5
    mk2 4 14 159,              -- 189: 2*up5
    mk2 4 189 160,             -- 190: 2*up5/u5
    mk2 4 72 49,               -- 191: d4_2/D
    mk2 2 190 191,             -- 192
    mk2 4 10 192,              -- 193: x5*(...)
    mk2 3 193 13,              -- 194: x5*(...) - 1
    mk2 4 177 194,             -- 195: M5*(...)
    mk2 4 14 10,               -- 196: 2*x5
    mk2 4 196 188,             -- 197: 2*x5*Mp5
    mk2 3 195 197,             -- 198: t55_num
    mk2 4 0 158,               -- 199: y1*u5
    mk2 5 199 0,               -- 200: inv(y1*u5)
    mk2 4 198 200,             -- 201: t55
    mk2 2 154 201              -- 202: t44_45 + t55
  ]
  p0 ++ bInit ++ bDel ++ bS ++ bd41 ++ bd42 ++ bd43 ++ br1 ++ br2 ++ br3 ++ bPart4 ++ bPart5

/-! ## 5. Standard `mkNodes` Adapters for `checkLpTreeL2Plus` -/

/-- Build the common evaluator adapter for the weighted-azimuth cosine target. -/
def mkRhazimCosAdapter (rhSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [u0, u1, u2, u3, v0, v1, v2, v3] =>
      mkRhazimCosNodes rhSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3
  | _, _ => []

/-- Build the common evaluator adapter for the solid-angle tangent target. -/
def mkSolTanAdapter (negSign useSq : Bool) (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [] => if useSq then mkSolTanNodes negSign true uc0 uy remQ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if !useSq then mkSolTanNodes negSign false uc0 uy remQ s0 s1 s2 s3 else []
  | _, _ => []

/-- Build the common evaluator adapter for the M expression target. -/
def mkMOnlyAdapter (slot : Fin 3) : Nat → List QR → List (NNode 6) :=
  fun _ _ => mkMOnlyNodes slot

/-- Build the common evaluator adapter for the mu expression target. -/
def mkMuAdapter (slot : Fin 3) (cLin : QR) : Nat → List QR → List (NNode 6)
  | _, [] => if cLin.n == 0 then mkMuNodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if cLin.n != 0 then mkMuNodes slot cLin s0 s1 s2 s3 else []
  | _, _ => []

/-- Build the common evaluator adapter for the edge-square derivative target. -/
def mkUy2Adapter (slot : Fin 3) (cLin : QR) : Nat → List QR → List (NNode 6)
  | _, [] => if cLin.n == 0 then mkUy2Nodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if cLin.n != 0 then mkUy2Nodes slot cLin s0 s1 s2 s3 else []
  | _, _ => []

/-- Build the common evaluator adapter for the linear combination of clean derivatives target. -/
def mkCleanDerivLinAdapter (slot : Fin 3) (negate : Bool) (cLin aDih : QR) :
    Nat → List QR → List (NNode 6)
  | _, [] => if cLin.n == 0 then mkCleanDerivLinNodes slot negate cLin aDih ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if cLin.n != 0 then mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 else []
  | _, _ => []

/-- Build the common evaluator adapter for the pure concavity target. -/
def mkPureConcAdapter (slot : Fin 3) : Nat → List QR → List (NNode 6) :=
  fun _ _ => mkPureConcNodes slot

/-- Build the common evaluator adapter for the simplex concavity target. -/
def mkSimplexConcAdapter : Nat → List QR → List (NNode 6) :=
  fun _ _ => mkSimplexConcNodes

end Kepler.Nli.Engines.LpCompact
