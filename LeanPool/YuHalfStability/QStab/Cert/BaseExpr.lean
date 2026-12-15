/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.PairExpr

/-!
# C-B3: the reduced base condition as a generic formula (core-only)

`(M)` Lemma 9.11 (9.29) / `QStab.Sec9.BaseReduced` (`QStab/Stage2/Conditions.lean`): for `r ∈ [r₀, r₁]`,
`ρ = √(1 - (r² - 1)²)` and the seven representatives `f = baseFun (baseSets idx)` on `{-1, 1}³`,
`E G((1 + T_ρ f)/2) - (r - 1) B̂(E f) > 0`.

The left side is written once over an arbitrary `QStab.Sec9.Arith α` (`QStab/Stage2/PairExpr.lean`), mirroring
the definitions operation by operation (`refs/check/programs/induction.py`, `base`, l. 352-379; first version by W3):

* the points of `{-1, 1}³` are the codes `0, …, 7` (bit `i` = coordinate `i`, as `QStab.Sec9.code3`);
* the noise kernel factor is `kfac ρ a b = (1 + ρ)/2` if `a = b` and `(1 - ρ)/2` otherwise; the weight of `(x, y)`
  is the product of the three factors (in the order of `Fin.prod_univ_three`);
* `p_x = Σ_{y ∈ S} w(x, y)` and `q_x = Σ_{y ∉ S} w(x, y)` are sums of positive terms (as in `induction.py`; this
  avoids the cancellation in `1 - p_x`, which is tiny for the dual sets), and
  `G(p) = (√(1 + √(4 p q)) - 1) (2p + hλ(h))/(1 + hλ(h))`, `h = 2√(pq)`;
* `E f = (1/8) Σ_y f(y)` and `B̂(m) = (1 - m²)(1 + Σ_j c_j m^j)`.

At `QStab.Sec9.realArith` these are the real quantities (`QStab/Cert/BaseBridge.lean`); the checker
(`QStab/Cert/BaseIv.lean`) evaluates them in the outward-rounded interval arithmetic of
`QStab/Stage2/Cont/Cert/Iv.lean`.
-/

@[expose] public section

namespace QStab.Sec9.CB3

open QStab.Sec9

section Generic

variable {α : Type} (A : Arith α)

/-- The kernel factor for bits `bx, by'`: `(1 + ρ)/2` if equal, `(1 - ρ)/2` otherwise (`kfac`). -/
def kf (ρ : α) (bx by' : Bool) : α :=
  if bx = by' then A.mul (A.add (A.ofInt 1) ρ) (A.ofRat 1 2) else A.mul (A.sub (A.ofInt 1) ρ) (A.ofRat 1 2)

/-- The noise weight `Π_i kfac ρ (x i) (y i)` for codes `x, y` (`Fin.prod_univ_three` order). -/
def wt (ρ : α) (x y : Nat) : α :=
  A.mul (A.mul (kf A ρ (x.testBit 0) (y.testBit 0)) (kf A ρ (x.testBit 1) (y.testBit 1)))
    (kf A ρ (x.testBit 2) (y.testBit 2))

/-- `Σ_{y < 8, (y ∈ S) = b} w(x, y)` (`S` given by its membership test `mem`), summed in the order `y = 0, …, 7`. -/
def wsum (ρ : α) (mem : Nat → Bool) (b : Bool) (x : Nat) : α :=
  (List.range 8).foldl (fun acc y => if mem y = b then A.add acc (wt A ρ x y) else acc) (A.ofInt 0)

/-- `G` in terms of `p` and `q = 1 - p`: `(√(1 + √(4pq)) - 1)(2p + hλ)/(1 + hλ)`, `h = 2√(pq)`,
`λ = L_G + U_G h + V_G h²`. -/
def G2 (p q : α) : α :=
  A.mul (A.sub (A.sqrt (A.add (A.ofInt 1) (A.sqrt (A.mul (A.ofInt 4) (A.mul p q))))) (A.ofInt 1))
    (A.div
      (A.add (A.mul (A.ofInt 2) p)
        (A.mul (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))
          (A.add (A.add A.LG (A.mul A.UG (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))
            (A.mul A.VG (A.sq (A.mul (A.ofInt 2) (A.sqrt (A.mul p q))))))))
      (A.add (A.ofInt 1)
        (A.mul (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))
          (A.add (A.add A.LG (A.mul A.UG (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))
            (A.mul A.VG (A.sq (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))))))

/-- `ρ(r) = √(1 - (r² - 1)²)` (`rhoOf`). -/
def rhoA (r : α) : α := A.sqrt (A.sub (A.ofInt 1) (A.sq (A.sub (A.sq r) (A.ofInt 1))))

/-- `E G((1 + T_ρ f)/2) = (1/8) Σ_x G(p_x, q_x)`, summed in the order `x = 0, …, 7`. -/
def EG (ρ : α) (mem : Nat → Bool) : α :=
  A.mul ((List.range 8).foldl (fun acc x => A.add acc (G2 A (wsum A ρ mem true x) (wsum A ρ mem false x)))
    (A.ofInt 0)) (A.ofRat 1 8)

/-- `E f = (1/8) Σ_y f(y)`. -/
def Ef (mem : Nat → Bool) : α :=
  A.mul ((List.range 8).foldl (fun acc y => A.add acc (if mem y then A.ofInt 1 else A.ofInt (-1)))
    (A.ofInt 0)) (A.ofRat 1 8)

/-- `m^(n+1)` by repeated multiplication (`m^(j+1) = m^j · m`). -/
def powS (m : α) : Nat → α
  | 0 => m
  | n + 1 => A.mul (powS m n) m

/-- `P̂(m) = 1 + Σ_{j=0}^{11} (coef_j / 10⁹) m^{j+1}` (`Phat`; `coef` = the list `10⁹ c₁, …, 10⁹ c₁₂`). -/
def PhatA (coef : List Int) (m : α) : α :=
  (List.range 12).foldl (fun acc j => A.add acc (A.mul (A.ofRat (coef.getD j 0) 1000000000) (powS A m j)))
    (A.ofInt 1)

/-- `B̂(m) = (1 - m²) P̂(m)`. -/
def BhatA (coef : List Int) (m : α) : α := A.mul (A.sub (A.ofInt 1) (A.sq m)) (PhatA A coef m)

/-- The base gap `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)`, `ρ = ρ(r)`, for the function with positive set `mem`. -/
def baseGap (coef : List Int) (mem : Nat → Bool) (r : α) : α :=
  A.sub (EG A (rhoA A r) mem) (A.mul (A.sub r (A.ofInt 1)) (BhatA A coef (Ef A mem)))

end Generic

/-- Membership tests of the seven base sets (`baseSets`): `{7}`, `{7,6}`, `{7,6,5}`, `{1,…,7}`, `{2,…,7}`,
`{3,…,7}`, `{3,5,6,7}`. -/
def memOf : Nat → Nat → Bool
  | 0, y => y == 7
  | 1, y => y == 7 || y == 6
  | 2, y => y == 7 || y == 6 || y == 5
  | 3, y => Nat.ble 1 y && Nat.ble y 7
  | 4, y => Nat.ble 2 y && Nat.ble y 7
  | 5, y => Nat.ble 3 y && Nat.ble y 7
  | _, y => y == 3 || y == 5 || y == 6 || y == 7

end QStab.Sec9.CB3
