/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.PairExpr

/-!
# Stage C Parameterized Tuple Formulas for the Pair Certificate (`(U)` Sec. 3.1; `induction.py`)

This file imports only `QStab.Stage2.PairExpr` (core Lean only, no Mathlib), and parameterizes `NMR`, `pair1`,
`pair2`, `pair3` by the per-cell splitting constants `(L U V : α)` (`(U)` eq. `(split)`, l. 404-408, 509-645;
`refs/loop/programs/{induction.py, high_induction.py, seven_induction.py}`).
-/

@[expose] public section

namespace QStab.Stage3

open QStab.Sec9

/-- Parameterized functions `N`, `M`, `R` (`(U)` l. 512-521; `induction.py` `NMR`, l. 151-162) for splitting
parameters `(L, U, V)`:
with `c = √(1 - y²)`, `h = 2yc`, `λ = L + U h + V h²`, `η = 1/(1 + hλ)`, `a = 1 - y/(1+c)`,
`N = 2a(y + cλ)η`, `R = 2ca(c + yλ)η`,
`M = η(-2 + 2Ly/(1+c) - 4c²(U + 2Vyc) + 2(y + cλ)/(1+c) + 4Lcλ)`.
Generic over the arithmetic `B : Arith β`, so it applies both to scalars and to tuples. -/
def NMR {β : Type} (B : Arith β) (L U V : β) (y : β) (which : Which) : β :=
  let one := B.ofInt 1
  let two := B.ofInt 2
  let c := B.sqrt (B.sub one (B.mul y y))
  let h := B.mul (B.mul two y) c
  let la := B.add (B.add L (B.mul U h)) (B.mul (B.mul V h) h)
  let eta := B.inv (B.add one (B.mul h la))
  let a := B.sub one (B.div y (B.add one c))
  match which with
  | .N => B.mul (B.mul (B.mul two a) (B.add y (B.mul c la))) eta
  | .R => B.mul (B.mul (B.mul (B.mul two c) a) (B.add c (B.mul y la))) eta
  | .M =>
    B.mul eta
      (B.add
        (B.add
          (B.sub
            (B.add (B.ofInt (-2)) (B.div (B.mul (B.mul two L) y) (B.add one c)))
            (B.mul (B.mul (B.mul (B.ofInt 4) c) c) (B.add U (B.mul (B.mul (B.mul two V) y) c))))
          (B.div (B.mul two (B.add y (B.mul c la))) (B.add one c)))
        (B.mul (B.mul (B.mul (B.ofInt 4) L) c) la))

section Pair

variable {α : Type} (A : Arith α)

/-- Case 1 of `(U)` Sec. 3.1 (l. 556-581; `induction.py` l. 168-189): `(Z₁, E₁)` at `(u, v, δ)` for splitting
`(L, U, V)` and cell parameters `(α, Λ, μ)`, with `g₀ = 2L`. -/
def pair1 (L U V al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let g0 := A.mul (A.ofInt 2) L
  let LT := Tup.const A L
  let UT := Tup.const A U
  let VT := Tup.const A V
  let s2 := s2of A d
  let omega := A.sub one (A.mul u u)
  let phiTup := fun w : α =>
    TA.mul (TA.mul (idTup A u w) (sqrtTup A u w))
      (NMR TA LT UT VT (TA.mul (sqrtTup A u w) (Tup.const A v)) .M)
  let va := phiTup (wstar A u d)
  let vb := phiTup (tstar A u d)
  let Z := A.div (A.add va.t012 vb.t012) (A.ofInt 8)
  let Fv := va.t02
  let sig := A.add (A.mul al (A.sub g0 (A.mul v (NMR A L U V v .M))))
    (A.mul (A.mul (A.mul (A.sub one al) u) u) (A.sub g0 (A.mul (A.mul v u) (NMR A L U V (A.mul v u) .M))))
  let E := A.sub
    (A.add (A.mul Z sig) (A.mul (A.mul (A.mul (A.mul (A.mul (A.mul la s2) v) omega) omega) Z) Z))
    (A.div (A.mul (A.mul (A.mul mu v) Fv) Fv) (A.mul g0 g0))
  (Z, E)

/-- Case 2 of `(U)` Sec. 3.1 (l. 583-599; `induction.py` l. 190-194): `(Z₂, E₂)` at `(u, v, δ)` for splitting
`(L, U, V)` and cell parameters `(α, Λ, μ)`, with `g₀ = 2L`. -/
def pair2 (L U V al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let g0 := A.mul (A.ofInt 2) L
  let LT := Tup.const A L
  let UT := Tup.const A U
  let VT := Tup.const A V
  let s2 := s2of A d
  let omega := A.sub one (A.mul u u)
  let chiTup := fun w : α =>
    TA.mul (sqrtTup A u w) (NMR TA LT UT VT (TA.mul (sqrtTup A u w) (Tup.const A v)) .R)
  let va := chiTup (wstar A u d)
  let vb := chiTup (tstar A u d)
  let Z := A.div (A.neg (A.add va.t012 vb.t012)) (A.ofInt 8)
  let Fv := va.t02
  let sig := A.add (A.mul (A.mul al u) (NMR A L U V (A.mul v u) .R))
    (A.mul (A.sub one al) (NMR A L U V v .R))
  let E := A.sub (A.mul Z (A.add sig (A.mul (A.mul (A.mul (A.mul la s2) omega) omega) Z)))
    (A.mul mu (A.sq (A.add v (A.div Fv g0))))
  (Z, E)

/-- Case 3 of `(U)` Sec. 3.1 (l. 601-629; `induction.py` l. 196-208): `(Y₃, E₃)` at `(l, u, δ)` for splitting
`(L, U, V)` and cell parameters `(α, Λ, μ)`, with `g₀ = 2L`. -/
def pair3 (L U V al la mu l u d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let g0 := A.mul (A.ofInt 2) L
  let LT := Tup.const A L
  let UT := Tup.const A U
  let VT := Tup.const A V
  let s2 := s2of A d
  let z := A.sub (A.sub one (A.mul l l)) (A.mul u u)
  let lp := A.sqrt (A.add (A.mul l l) (A.mul d z))
  let up := A.sqrt (A.add (A.mul u u) (A.mul d z))
  let nt := NMR TA LT UT VT (idTup2 A l lp) .N
  let rt := NMR TA LT UT VT (idTup2 A u up) .R
  let P := A.add nt.t1 (A.div (A.mul (A.mul l l) nt.t01) (A.add l lp))
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let Y := A.add P (A.div QQ (A.add u up))
  let K := A.div Y (A.mul (A.mul (A.ofInt 8) (A.sub one d)) z)
  let theta := A.sub one (A.div (A.sub (A.mul u rt.t0) (A.mul (A.mul l l) nt.t0)) (A.mul g0 z))
  let S := A.add (A.mul (A.mul al u) rt.t0) (A.mul (A.mul (A.mul (A.sub one al) l) l) nt.t0)
  let E := A.sub (A.mul K (A.add S (A.mul (A.mul (A.mul (A.mul la s2) z) z) K)))
    (A.mul (A.mul mu theta) theta)
  (Y, E)

end Pair

end QStab.Stage3
