/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.CenteredComputation

/-! Fixed-point bounds for interpolation in the total deficit and the edge proportion. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions

/-- Data indexed by the four lower and upper combinations of a parameter rectangle. -/
structure Corners (α : Type) where
  /-- Value at the lower total deficit and lower fraction. -/
  ll : α
  /-- Value at the lower total deficit and upper fraction. -/
  lh : α
  /-- Value at the upper total deficit and lower fraction. -/
  hl : α
  /-- Value at the upper total deficit and upper fraction. -/
  hh : α
  deriving DecidableEq, Inhabited

/-- Add two sets of integer corner values componentwise. -/
def Corners.add (a b : Corners ℤ) : Corners ℤ := ⟨a.ll+b.ll, a.lh+b.lh, a.hl+b.hl, a.hh+b.hh⟩
/-- The zero integral contribution at each of the four corners. -/
def zeros : Corners ℤ := ⟨0,0,0,0⟩

/-- Shared interval and derivative data for quadrature on one parameter rectangle. -/
structure Prepared where
  /-- Jets along the total-deficit direction. -/
  alongTotal : Params Jet
  /-- Jets along the fraction direction. -/
  alongFraction : Params Jet
  /-- Parameter enclosures specialized to the four rectangle corners. -/
  corners : Corners (Params Interval)
  /-- The interpolation error coefficient from the width of the total-deficit interval. -/
  totalFactor : Interval
  /-- The interpolation error coefficient from the width of the fraction interval. -/
  fractionFactor : Interval
  deriving DecidableEq, Inhabited

/-- The first instruction of the original parameter program computes the total
deficit. Its value on this parameterization is the input total. -/
def pathParams (p : ℕ) (A T : Jet) : Option (Params Jet) :=
  let a := Jet.mul p A (Jet.sub (Jet.const p (Interval.integer p 1)) T)
  let b := Jet.mul p A T
  (Program.jet p parameterProgram.tail (pushEnv A (parameterEnv a b))).map paramsOut

/-- Evaluate parameter intervals at one corner in total-and-fraction coordinates. -/
def cornerParams (p : ℕ) (A T : Interval) : Option (Params Interval) :=
  paramsInterval p (Interval.mul p A ((Interval.integer p 1).sub T)) (Interval.mul p A T)

/-- The secant interpolation error coefficient, one eighth of the squared interval width. -/
def factor (p : ℕ) (x y : Interval) : Interval := Interval.div p (Interval.sq p (y.sub x))
    (Interval.integer p 8)

/-- Compute the data needed for interpolation and evaluation at the four rectangle corners. -/
def prepare (p : ℕ) (A₀ A₁ T₀ T₁ : Interval) : Option Prepared :=
  let A := Interval.span A₀ A₁
  let T := Interval.span T₀ T₁
  (pathParams p (Jet.var p A) (Jet.const p T)).bind fun pa ↦
  (pathParams p (Jet.const p A) (Jet.var p T)).bind fun pt ↦
  (cornerParams p A₀ T₀).bind fun ll ↦ (cornerParams p A₀ T₁).bind fun lh ↦
  (cornerParams p A₁ T₀).bind fun hl ↦ (cornerParams p A₁ T₁).map fun hh ↦
    ⟨pa, pt, ⟨ll,lh,hl,hh⟩, factor p A₀ A₁, factor p T₀ T₁⟩

/-- Enclose a fixed-point coefficient by identical endpoints. -/
def singleton (z : ℤ) : Interval := ⟨z,z⟩

/-- Combine midpoint quadrature and parameter interpolation errors on one spatial cell. -/
def errorBound (p : ℕ) (half fa ft : Interval) (sx sy pa pt : Interval) : Interval :=
  let fs := Interval.div p (Interval.sq p half) (Interval.integer p 6)
  (Interval.mul p fs (singleton (sx.absMax+sy.absMax))).add
    (Interval.mul p fa (singleton (max 0 pa.hi))) |>.add (Interval.mul p ft (singleton (max 0
      pt.hi)))

/-- A dyadic lower bound on one corrected corner's spatial cell integral. -/
def cornerValue (p : ℕ) (err area U V : Interval) (par : Params Interval) : Option ℤ :=
  (valuesInterval p par U V).map fun m ↦ (Interval.mul p (m.V.sub err) area).lo

/-- Compute the four lower bounds for one cell with common derivative error corrections. -/
def lower (p : ℕ) (prepared : Prepared) (U V Um Vm half area : Interval) : Option (Corners ℤ) :=
  let par := prepared.alongTotal.map Jet.v
  (valuesJet p (par.map (Jet.const p)) (Jet.var p U) (Jet.const p V)).bind fun js ↦
  (valuesJet p (par.map (Jet.const p)) (Jet.const p U) (Jet.var p V)).bind fun jt ↦
  (valuesInterval p par Um Vm).bind fun mid ↦
  if CenteredProjective.retained p half mid js jt then
    (valuesJet p prepared.alongTotal (Jet.const p Um) (Jet.const p Vm)).bind fun ja ↦
    (valuesJet p prepared.alongFraction (Jet.const p Um) (Jet.const p Vm)).bind fun jp ↦
    let err := errorBound p half prepared.totalFactor prepared.fractionFactor js.V.dd jt.V.dd
      ja.V.dd jp.V.dd
    (cornerValue p err area Um Vm prepared.corners.ll).bind fun ll ↦
    (cornerValue p err area Um Vm prepared.corners.lh).bind fun lh ↦
    (cornerValue p err area Um Vm prepared.corners.hl).bind fun hl ↦
    (cornerValue p err area Um Vm prepared.corners.hh).map fun hh ↦ ⟨ll,lh,hl,hh⟩
  else none

/-- Evaluate the four bounds on a retained cell and return zero on a masked cell. -/
def cell (p n : ℕ) (masks : Array ℕ) (prepared : Prepared) (i j : ℕ) : Option (Corners ℤ) :=
  if (masks[i]?.getD 0).testBit j then
    lower p prepared (ProjectivePointIntegral.span p n i) (ProjectivePointIntegral.span p n j)
      (ProjectivePointIntegral.midpoint p n i) (ProjectivePointIntegral.midpoint p n j)
      (ProjectivePointIntegral.halfWidth p n) (ProjectivePointIntegral.area p n)
  else some zeros

/-- Sum four-corner contributions through a range, propagating any failed computation. -/
def sumRange : ℕ → (ℕ → Option (Corners ℤ)) → Option (Corners ℤ)
  | 0, _ => some zeros
  | n + 1, f => (sumRange n f).bind fun s ↦ (f n).map (Corners.add s)

/-- Compute the four parameter corner sums for a masked spatial grid. -/
def check (p n : ℕ) (masks : Array ℕ) (A₀ A₁ T₀ T₁ : Interval) : Option (Corners ℤ) :=
  (prepare p A₀ A₁ T₀ T₁).bind fun par ↦ sumRange n fun i ↦ sumRange n fun j ↦ cell p n masks par i
      j

theorem add_zero (s : Corners ℤ) : s.add zeros = s := by cases s; simp [Corners.add, zeros]
theorem add_assoc (a b c : Corners ℤ) : (a.add b).add c = a.add (b.add c) := by
  simp [Corners.add, Int.add_assoc]

theorem addRow {f : ℕ → Option (Corners ℤ)} {n : ℕ} {s v : Corners ℤ}
    (a : sumRange n f = some s) (b : f n = some v) : sumRange (n + 1) f = some (s.add v) := by
  simp [sumRange, a, b]

theorem appendBlock {f : ℕ → Option (Corners ℤ)} {n k : ℕ} {s v : Corners ℤ}
    (pref : sumRange n f = some s) (part : sumRange k (fun j ↦ f (n + j)) = some v) :
    sumRange (n + k) f = some (s.add v) := by
  induction k generalizing v with
  | zero =>
    simp only [sumRange, Option.some.injEq] at part
    subst v
    simpa only [Nat.add_zero, add_zero] using pref
  | succ k ih =>
    simp only [sumRange, Option.bind_eq_some_iff, Option.map_eq_some_iff] at part
    obtain ⟨u,hu,w,hw,rfl⟩ := part
    simpa only [Nat.add_succ, add_assoc] using addRow (ih hu) hw

end BlaschkeLebesgue.Certificates.PairChord
