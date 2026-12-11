/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.CenteredComputation

/-! Fixed-point bounds for interpolation in the total deficit and the edge proportion. -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions

structure Corners (α : Type) where
  ll : α
  lh : α
  hl : α
  hh : α
  deriving DecidableEq, Inhabited

def Corners.add (a b : Corners ℤ) : Corners ℤ := ⟨a.ll+b.ll, a.lh+b.lh, a.hl+b.hl, a.hh+b.hh⟩
def zeros : Corners ℤ := ⟨0,0,0,0⟩

structure Prepared where
  alongTotal : Params Jet
  alongFraction : Params Jet
  corners : Corners (Params Interval)
  totalFactor : Interval
  fractionFactor : Interval
  deriving DecidableEq, Inhabited

/-- The first instruction of the original parameter program computes the total
deficit. Its value on this parameterization is the input total. -/
def pathParams (p : ℕ) (A T : Jet) : Option (Params Jet) :=
  let a := Jet.mul p A (Jet.sub (Jet.const p (Interval.integer p 1)) T)
  let b := Jet.mul p A T
  (Program.jet p parameterProgram.tail (pushEnv A (parameterEnv a b))).map paramsOut

def cornerParams (p : ℕ) (A T : Interval) : Option (Params Interval) :=
  paramsInterval p (Interval.mul p A ((Interval.integer p 1).sub T)) (Interval.mul p A T)

def factor (p : ℕ) (x y : Interval) : Interval := Interval.div p (Interval.sq p (y.sub x))
    (Interval.integer p 8)

def prepare (p : ℕ) (A₀ A₁ T₀ T₁ : Interval) : Option Prepared :=
  let A := Interval.span A₀ A₁
  let T := Interval.span T₀ T₁
  (pathParams p (Jet.var p A) (Jet.const p T)).bind fun pa ↦
  (pathParams p (Jet.const p A) (Jet.var p T)).bind fun pt ↦
  (cornerParams p A₀ T₀).bind fun ll ↦ (cornerParams p A₀ T₁).bind fun lh ↦
  (cornerParams p A₁ T₀).bind fun hl ↦ (cornerParams p A₁ T₁).map fun hh ↦
    ⟨pa, pt, ⟨ll,lh,hl,hh⟩, factor p A₀ A₁, factor p T₀ T₁⟩

def singleton (z : ℤ) : Interval := ⟨z,z⟩

def errorBound (p : ℕ) (half fa ft : Interval) (sx sy pa pt : Interval) : Interval :=
  let fs := Interval.div p (Interval.sq p half) (Interval.integer p 6)
  (Interval.mul p fs (singleton (sx.absMax+sy.absMax))).add
    (Interval.mul p fa (singleton (max 0 pa.hi))) |>.add (Interval.mul p ft (singleton (max 0
      pt.hi)))

def cornerValue (p : ℕ) (err area U V : Interval) (par : Params Interval) : Option ℤ :=
  (valuesInterval p par U V).map fun m ↦ (Interval.mul p (m.V.sub err) area).lo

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

def cell (p n : ℕ) (masks : Array ℕ) (prepared : Prepared) (i j : ℕ) : Option (Corners ℤ) :=
  if (masks[i]?.getD 0).testBit j then
    lower p prepared (ProjectivePointIntegral.span p n i) (ProjectivePointIntegral.span p n j)
      (ProjectivePointIntegral.midpoint p n i) (ProjectivePointIntegral.midpoint p n j)
      (ProjectivePointIntegral.halfWidth p n) (ProjectivePointIntegral.area p n)
  else some zeros

def sumRange : ℕ → (ℕ → Option (Corners ℤ)) → Option (Corners ℤ)
  | 0, _ => some zeros
  | n + 1, f => (sumRange n f).bind fun s ↦ (f n).map (Corners.add s)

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
