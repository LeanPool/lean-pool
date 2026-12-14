/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.Generic
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Leaf

@[expose] public section

namespace QStab.Cert.Pair.Case3Cache

open QStab.Sec9 PTree

/-- The three divided-difference fields read by the Case 3 evaluator. -/
structure TwoNode (α : Type) where
  /-- Value at the first node. -/
  t0 : α
  /-- Value at the second node. -/
  t1 : α
  /-- Divided difference of the two nodes. -/
  t01 : α

/-- Keep the fields read by the Case 3 expression. -/
def project {α : Type} (t : Tup α) : TwoNode α := ⟨t.t0, t.t1, t.t01⟩

/-- Product in the original operation order on the three retained fields. -/
def twoNodeMul {α : Type} (A : Arith α) (a b : TwoNode α) : TwoNode α :=
  ⟨A.mul a.t0 b.t0, A.mul a.t1 b.t1,
    A.add (A.mul a.t0 b.t01) (A.mul a.t01 b.t1)⟩

/-- Inverse in the original operation order on the three retained fields. -/
def twoNodeInv {α : Type} (A : Arith α) (c : TwoNode α) : TwoNode α :=
  let v0 := A.inv c.t0
  let v1 := A.inv c.t1
  ⟨v0, v1, A.mul (A.mul (A.neg c.t01) v0) v1⟩

/-- Square root in the original operation order on the three retained fields. -/
def twoNodeSqrt {α : Type} (A : Arith α) (c : TwoNode α) : TwoNode α :=
  let v0 := A.sqrt c.t0
  let v1 := A.sqrt c.t1
  ⟨v0, v1, A.div c.t01 (A.add v0 v1)⟩

/-- Arithmetic projected to the two-node values and their divided difference. -/
def twoNodeArith {α : Type} (A : Arith α) : Arith (TwoNode α) where
  ofRat n d := ⟨A.ofRat n d, A.ofRat n d, A.ofInt 0⟩
  add a b := ⟨A.add a.t0 b.t0, A.add a.t1 b.t1, A.add a.t01 b.t01⟩
  neg a := ⟨A.neg a.t0, A.neg a.t1, A.neg a.t01⟩
  mul := twoNodeMul A
  inv := twoNodeInv A
  sqrt := twoNodeSqrt A
  sq a := twoNodeMul A a a

private theorem project_rel {α : Type} (A : Arith α) :
    ArithRel (twoNodeArith A) (tupArith A) (fun a b => a = project b) where
  ofRat n d := rfl
  add ha hb := by rw [ha, hb] <;> rfl
  neg ha := by rw [ha] <;> rfl
  mul ha hb := by rw [ha, hb] <;> rfl
  inv ha := by rw [ha] <;> rfl
  sqrt ha := by rw [ha] <;> rfl
  sq ha := by rw [ha] <;> rfl

theorem projectNMR {α : Type} (A : Arith α) (t : Tup α) (w : Which) :
    NMR (twoNodeArith A) (project t) w = project (NMR (tupArith A) t w) :=
  NMR_rel (project_rel A) (show project t = project t from rfl) w

/-- Intermediate values of the Case 3 `N` expression at its first node. -/
structure LeftValues (α : Type) where
  /-- The positive square root of `1 - y²`. -/
  cosine : α
  /-- Twice the first-node coordinate. -/
  twiceY : α
  /-- The product `2 * y * cosine`. -/
  wave : α
  /-- The linear term in the slope polynomial, with coefficient `UG`. -/
  linear : α
  /-- The wave value scaled by `VG`, before the second multiplication. -/
  weighted : α
  /-- The quadratic term in the slope polynomial, with coefficient `VG`. -/
  quadratic : α
  /-- The constant and linear terms of the slope polynomial. -/
  slopeLinear : α
  /-- The slope polynomial evaluated at the wave value. -/
  slope : α
  /-- The inverse of `1 + wave * slope`. -/
  eta : α
  /-- The inverse of `1 + cosine`. -/
  inverseOnePlusCosine : α
  /-- The product of the node coordinate and the inverse of `1 + cosine`. -/
  quotient : α
  /-- The difference between one and the quotient. -/
  contraction : α
  /-- Twice the contraction factor. -/
  twiceContraction : α
  /-- The slope multiplied by the cosine. -/
  cosineSlope : α
  /-- The sum of the node coordinate and the cosine-weighted slope. -/
  numerator : α
  /-- The numerator after multiplication by twice the contraction. -/
  numeratorScaled : α
  /-- The value of `N` after multiplying the scaled numerator by `eta`. -/
  result : α
  deriving DecidableEq

/-- The left-node computations for N, in their original operation order. -/
def leftValues {α : Type} (A : Arith α) (y : α) : LeftValues α :=
  let one := A.ofInt 1
  let two := A.ofInt 2
  let cosine := A.sqrt (A.sub one (A.mul y y))
  let twiceY := A.mul two y
  let wave := A.mul twiceY cosine
  let linear := A.mul A.UG wave
  let weighted := A.mul A.VG wave
  let quadratic := A.mul weighted wave
  let slopeLinear := A.add A.LG linear
  let slope := A.add slopeLinear quadratic
  let eta := A.inv (A.add one (A.mul wave slope))
  let inverseOnePlusCosine := A.inv (A.add one cosine)
  let quotient := A.mul y inverseOnePlusCosine
  let contraction := A.sub one quotient
  let twiceContraction := A.mul two contraction
  let cosineSlope := A.mul cosine slope
  let numerator := A.add y cosineSlope
  let numeratorScaled := A.mul twiceContraction numerator
  let result := A.mul numeratorScaled eta
  ⟨cosine, twiceY, wave, linear, weighted, quadratic, slopeLinear, slope, eta,
    inverseOnePlusCosine, quotient, contraction, twiceContraction, cosineSlope,
    numerator, numeratorScaled, result⟩

/-- Reuse the supplied value and retain both remaining fields. -/
def withLeftValue {α : Type} (x : TwoNode α) (left : α) : TwoNode α := ⟨left, x.t1, x.t01⟩

/-- Inverse with the same left result used directly in the divided difference. -/
def invWithLeft {α : Type} (A : Arith α) (x : TwoNode α) (left : α) : TwoNode α :=
  let right := A.inv x.t1
  ⟨left, right, A.mul (A.mul (A.neg x.t01) left) right⟩

/-- Square root with the same left result used directly in the divided difference. -/
def sqrtWithLeft {α : Type} (A : Arith α) (x : TwoNode α) (left : α) : TwoNode α :=
  let right := A.sqrt x.t1
  ⟨left, right, A.div x.t01 (A.add left right)⟩

/-- Compute the right and divided-difference results using the supplied left-node results. -/
def nWithLeft {α : Type} (A : Arith α) (y : TwoNode α) (saved : LeftValues α) : TwoNode α :=
  let T := twoNodeArith A
  let one := T.ofInt 1
  let two := T.ofInt 2
  let cosine := sqrtWithLeft A (T.sub one (T.mul y y)) saved.cosine
  let twiceY := withLeftValue (T.mul two y) saved.twiceY
  let wave := withLeftValue (T.mul twiceY cosine) saved.wave
  let linear := withLeftValue (T.mul T.UG wave) saved.linear
  let weighted := withLeftValue (T.mul T.VG wave) saved.weighted
  let quadratic := withLeftValue (T.mul weighted wave) saved.quadratic
  let slopeLinear := withLeftValue (T.add T.LG linear) saved.slopeLinear
  let slope := withLeftValue (T.add slopeLinear quadratic) saved.slope
  let eta := invWithLeft A (T.add one (T.mul wave slope)) saved.eta
  let inverseOnePlusCosine := invWithLeft A (T.add one cosine) saved.inverseOnePlusCosine
  let quotient := withLeftValue (T.mul y inverseOnePlusCosine) saved.quotient
  let contraction := withLeftValue (T.sub one quotient) saved.contraction
  let twiceContraction := withLeftValue (T.mul two contraction) saved.twiceContraction
  let cosineSlope := withLeftValue (T.mul cosine slope) saved.cosineSlope
  let numerator := withLeftValue (T.add y cosineSlope) saved.numerator
  let numeratorScaled := withLeftValue (T.mul twiceContraction numerator) saved.numeratorScaled
  withLeftValue (T.mul numeratorScaled eta) saved.result

theorem nWithLeft_eq {α : Type} (A : Arith α) (y : TwoNode α) :
    nWithLeft A y (leftValues A y.t0) = NMR (twoNodeArith A) y .N := rfl

/-- Evaluate both Case 3 pair expressions using the supplied first-node values. -/
def pair3WithLeft {α : Type} (A : Arith α) (al la mu l u d : α) (saved : LeftValues α) : α × α :=
  let TA := twoNodeArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let z := A.sub (A.sub one (A.mul l l)) (A.mul u u)
  let lp := A.sqrt (A.add (A.mul l l) (A.mul d z))
  let up := A.sqrt (A.add (A.mul u u) (A.mul d z))
  let nt := nWithLeft A (project (idTup2 A l lp)) saved
  let rt := NMR TA (project (idTup2 A u up)) .R
  let P := A.add nt.t1 (A.div (A.mul (A.mul l l) nt.t01) (A.add l lp))
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let Y := A.add P (A.div QQ (A.add u up))
  let K := A.div Y (A.mul (A.mul (A.ofInt 8) (A.sub one d)) z)
  let theta := A.sub one (A.div (A.sub (A.mul u rt.t0) (A.mul (A.mul l l) nt.t0)) (A.mul A.g0 z))
  let S := A.add (A.mul (A.mul al u) rt.t0) (A.mul (A.mul (A.mul (A.sub one al) l) l) nt.t0)
  let E := A.sub (A.mul K (A.add S (A.mul (A.mul (A.mul (A.mul la s2) z) z) K)))
    (A.mul (A.mul mu theta) theta)
  (Y, E)

private theorem nWithLeft_id_eq {α : Type} (A : Arith α) (l l' : α) :
    nWithLeft A (project (idTup2 A l l')) (leftValues A l) =
      project (NMR (tupArith A) (idTup2 A l l') .N) :=
  (nWithLeft_eq A (project (idTup2 A l l'))).trans (projectNMR A _ .N)

theorem pair3WithLeft_eq {α : Type} (A : Arith α) (al la mu l u d : α) :
    pair3WithLeft A al la mu l u d (leftValues A l) = pair3 A al la mu l u d := by
  simp only [pair3WithLeft, pair3, nWithLeft_id_eq, projectNMR]
  rfl

/-- The two evaluation modes stored for one first-axis interval. -/
structure AxisValues where
  /-- The interval-jet values used for enclosure and positivity checks. -/
  jet : LeftValues J
  /-- The values at the interval's centre used by the fallback check. -/
  centre : LeftValues B

/-- The only key is the first axis's exact interval. -/
def axisValues (lo h : Nat) : AxisValues :=
  ⟨leftValues jetArith ⟨valB lo h, exB h, B.zero, B.zero⟩,
    leftValues ballArith (ctrB lo h)⟩

/-- Check a Case 3 leaf after obtaining first-node values for the box. -/
def checkLeafWithLeft (read : Nat → Nat → AxisValues) (q : CellQ) (b : DBox) : Bool :=
  let saved := read b.lo0 b.h0
  let r := pair3WithLeft jetArith (J.ofRat q.aN q.aD) (J.ofRat q.lN q.lD)
    (J.ofRat q.mN q.mD) b.jet0 b.jet1 b.jet2 saved.jet
  J.ok r.1 && J.ok r.2 &&
    ((B.pos r.1.v && B.pos r.2.v) ||
      (let s := pair3WithLeft ballArith (B.ofRat q.aN q.aD) (B.ofRat q.lN q.lD)
        (B.ofRat q.mN q.mD) b.ctr0 b.ctr1 b.ctr2 saved.centre
       exprOK r.1 s.1 && exprOK r.2 s.2))

theorem checkLeafWithLeft_eq (read : Nat → Nat → AxisValues)
    (hr : ∀ lo h, read lo h = axisValues lo h) (q : CellQ) (b : DBox) :
    checkLeafWithLeft read q b = checkLeaf (evB3 q) b := by
  have hj : (read b.lo0 b.h0).jet = leftValues jetArith b.jet0 := by
    rw [hr]
    rfl
  have hc : (read b.lo0 b.h0).centre = leftValues ballArith b.ctr0 := by
    rw [hr]
    rfl
  have hj' : pair3WithLeft jetArith (J.ofRat q.aN q.aD) (J.ofRat q.lN q.lD)
      (J.ofRat q.mN q.mD) b.jet0 b.jet1 b.jet2 (read b.lo0 b.h0).jet =
      evB3 q J jetArith b.jet0 b.jet1 b.jet2 := by
    rw [hj, pair3WithLeft_eq]
    rfl
  have hc' : pair3WithLeft ballArith (B.ofRat q.aN q.aD) (B.ofRat q.lN q.lD)
      (B.ofRat q.mN q.mD) b.ctr0 b.ctr1 b.ctr2 (read b.lo0 b.h0).centre =
      evB3 q B ballArith b.ctr0 b.ctr1 b.ctr2 := by
    rw [hc, pair3WithLeft_eq]
    rfl
  simp only [checkLeafWithLeft, checkLeaf, hj', hc']

/-- Check the Case 3 splits and leaves with a shared first-axis lookup. -/
def checkTreeWithLeft (read : Nat → Nat → AxisValues) (q : CellQ) : PTree → DBox → Bool
  | .lf, b => checkLeafWithLeft read q b
  | .sp a left right, b =>
    b.splitOK a &&
      checkTreeWithLeft read q left (b.lower a) && checkTreeWithLeft read q right (b.upper a)

theorem checkTreeWithLeft_eq (read : Nat → Nat → AxisValues)
    (hr : ∀ lo h, read lo h = axisValues lo h) (q : CellQ) (t : PTree) (b : DBox) :
    checkTreeWithLeft read q t b = checkTree (evB3 q) t b := by
  induction t generalizing b with
  | lf => exact checkLeafWithLeft_eq read hr q b
  | sp a left right ihl ihr => simp only [checkTreeWithLeft, checkTree, ihl, ihr]

end QStab.Cert.Pair.Case3Cache
