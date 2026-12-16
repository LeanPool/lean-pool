/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module
public import LeanPool.BlaschkeLebesgue.Certificates.PairChordComputation

/-!
# Direct evaluation of the pair-chord integrand

Writing the fixed integrand program as interval or jet operations removes
register lookup and expression dispatch from each cell check. The two
evaluations agree on all inputs, including failed inverse and square-root
checks. The square root at the second coordinate is shared by the numerator
and determinant.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord
open FixedPoint ProjectiveExpressions

/-- The arithmetic operations in the fixed projective integrand. -/
structure IntegrandOperations (α : Type) where
  /-- Embed a rational constant in the evaluator's arithmetic. -/
  rational : ℚ → α
  /-- Add two enclosures. -/
  add : α → α → α
  /-- Subtract the second enclosure from the first. -/
  sub : α → α → α
  /-- Multiply two enclosures. -/
  mul : α → α → α
  /-- Square an enclosure using the specialized square rule. -/
  sq : α → α
  /-- Compute the reciprocal when its domain check succeeds. -/
  inv : α → Option α
  /-- Compute the square root when its domain check succeeds. -/
  sqrt : α → Option α

/-- Evaluate the projective integrand using its named intermediate values. -/
def directIntegrand {α : Type} (op : IntegrandOperations α) (par : Params α) (s t : α) :
    Option (Values α) := do
  let one := op.rational 1
  let x := op.mul par.T s
  let y := op.mul x t
  let xx := op.sq x
  let yy := op.sq y
  let invObliquity ← op.inv (op.sub one (op.sq par.c))
  let weight := op.add one (op.mul (op.add xx yy) invObliquity)
  let rootWeight ← op.sqrt weight
  let rootConstant ← op.sqrt (op.rational (3 / 4))
  let rootXX ← op.sqrt (op.add one xx)
  let rootYY ← op.sqrt (op.add one yy)
  let numerator := op.sub (op.add (op.mul rootConstant rootXX) (op.mul par.ra rootYY)) par.w
  let invRootWeight ← op.inv rootWeight
  let allocation := op.sub (op.mul numerator invRootWeight) one
  let invRootYY ← op.inv rootYY
  let determinant := op.sub one (op.mul (op.mul par.ra rootWeight) invRootYY)
  let quadratic := op.sub (op.mul (op.rational (47 / 32)) determinant)
    (op.mul (op.rational 2) (op.sq determinant))
  let invWeightProduct ← op.inv (op.mul weight rootWeight)
  let density := op.mul (op.mul (op.mul (op.mul (op.mul (op.rational 8) (op.sq par.T)) s)
    allocation) quadratic) invWeightProduct
  return ⟨allocation, determinant, density⟩

/-- Interpret the integrand operations on fixed-point intervals. -/
def intervalOperations (p : ℕ) : IntegrandOperations Interval where
  rational q := Interval.rational p q.num q.den
  add := Interval.add
  sub := Interval.sub
  mul := Interval.mul p
  sq := Interval.sq p
  inv x := if x.invCheck then some (Interval.inv p x) else none
  sqrt x := if x.sqrtCheck then some (Interval.sqrt p x) else none

/-- Interpret the integrand operations on second-order interval jets. -/
def jetOperations (p : ℕ) : IntegrandOperations Jet where
  rational q := Jet.const p (Interval.rational p q.num q.den)
  add := Jet.add
  sub := Jet.sub
  mul := Jet.mul p
  sq := Jet.sq p
  inv x := if x.v.invCheck then some (Jet.inv p x) else none
  sqrt x := if x.sqrtCheck p then some (Jet.sqrt p x) else none

/-- Evaluate one corner and apply its common interpolation correction. -/
def directCornerValue (p : ℕ) (err area U V : Interval) (par : Params Interval) : Option ℤ :=
  (directIntegrand (intervalOperations p) par U V).map
    fun m ↦ (Interval.mul p (m.V.sub err) area).lo

/-- Evaluate the four corrected corner bounds using the direct integrand. -/
def directLower (p : ℕ) (prepared : Prepared) (U V Um Vm half area : Interval) :
    Option (Corners ℤ) := do
  let par := prepared.alongTotal.map Jet.v
  let js ← directIntegrand (jetOperations p) (par.map (Jet.const p)) (Jet.var p U) (Jet.const p V)
  let jt ← directIntegrand (jetOperations p) (par.map (Jet.const p)) (Jet.const p U) (Jet.var p V)
  let mid ← directIntegrand (intervalOperations p) par Um Vm
  if CenteredProjective.retained p half mid js jt then
    let ja ← directIntegrand (jetOperations p) prepared.alongTotal (Jet.const p Um) (Jet.const p Vm)
    let jp ← directIntegrand (jetOperations p) prepared.alongFraction
      (Jet.const p Um) (Jet.const p Vm)
    let err := errorBound p half prepared.totalFactor prepared.fractionFactor js.V.dd jt.V.dd
      ja.V.dd jp.V.dd
    let ll ← directCornerValue p err area Um Vm prepared.corners.ll
    let lh ← directCornerValue p err area Um Vm prepared.corners.lh
    let hl ← directCornerValue p err area Um Vm prepared.corners.hl
    let hh ← directCornerValue p err area Um Vm prepared.corners.hh
    return ⟨ll, lh, hl, hh⟩
  else none

/-- Replay a masked quadrature cell using the direct integrand. -/
def directCell (p n : ℕ) (masks : Array ℕ) (prepared : Prepared) (i j : ℕ) :
    Option (Corners ℤ) :=
  if (masks[i]?.getD 0).testBit j then
    directLower p prepared (ProjectivePointIntegral.span p n i) (ProjectivePointIntegral.span p n j)
      (ProjectivePointIntegral.midpoint p n i) (ProjectivePointIntegral.midpoint p n j)
      (ProjectivePointIntegral.halfWidth p n) (ProjectivePointIntegral.area p n)
  else some zeros

private theorem shareOption {α β γ : Type} (x : Option α) (f : α → Option β)
    (g : α → β → α → Option γ) :
    (x.bind fun a ↦ (f a).bind fun b ↦ x.bind (g a b)) =
      (x.bind fun a ↦ (f a).bind fun b ↦ g a b a) := by
  cases x <;> rfl

private theorem directInterval_eq (p : ℕ) (par : Params Interval) (s t : Interval) :
    directIntegrand (intervalOperations p) par s t = valuesInterval p par s t := by
  simp only [directIntegrand, intervalOperations, valuesInterval, integrandProgram,
    Program.interval, Expr.interval, X, C, sq, rt, HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv,
    Add.add, Sub.sub, Mul.mul, Div.div, OfNat.ofNat, Bind.bind, Option.pure_def,
    Option.bind_some, Function.comp_apply,
    Option.map_eq_bind, Option.bind_assoc, integrandEnv, pushEnv, valuesOut, shareOption]

private theorem directJet_eq (p : ℕ) (par : Params Jet) (s t : Jet) :
    directIntegrand (jetOperations p) par s t = valuesJet p par s t := by
  simp only [directIntegrand, jetOperations, valuesJet, integrandProgram,
    Program.jet, Expr.jet, X, C, sq, rt, HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv,
    Add.add, Sub.sub, Mul.mul, Div.div, OfNat.ofNat, Bind.bind, Option.pure_def,
    Option.bind_some, Function.comp_apply,
    Option.map_eq_bind, Option.bind_assoc, integrandEnv, pushEnv, valuesOut, shareOption]

private theorem directCornerValue_eq (p : ℕ) (err area U V : Interval)
    (par : Params Interval) :
    directCornerValue p err area U V par = cornerValue p err area U V par := by
  simp only [directCornerValue, directInterval_eq, cornerValue]

private theorem directLower_eq (p : ℕ) (prepared : Prepared) (U V Um Vm half area : Interval) :
    directLower p prepared U V Um Vm half area = lower p prepared U V Um Vm half area := by
  simp only [directLower, lower, directInterval_eq, directJet_eq, directCornerValue_eq,
    Bind.bind, Option.map_eq_bind, Option.pure_def, Function.comp_def]

theorem directCell_eq (p n : ℕ) (masks : Array ℕ) (prepared : Prepared) :
    directCell p n masks prepared = cell p n masks prepared := by
  funext i j
  simp only [directCell, cell, directLower_eq]

/-- Check a range sum via the direct evaluator and transport it to the original cells. -/
def directSumDecision (p n : ℕ) (masks : Array ℕ) (prepared : Prepared)
    {term : ℕ → ℕ → Option (Corners ℤ)} (agree : directCell p n masks prepared = term)
    (count row : ℕ) (column : ℕ → ℕ) (result : Corners ℤ) :
    Decidable (sumRange count (fun j ↦ term row (column j)) = some result) :=
  decidable_of_iff
    (sumRange count (fun j ↦ directCell p n masks prepared row (column j)) = some result)
    (by rw [agree])

end BlaschkeLebesgue.Certificates.PairChord
