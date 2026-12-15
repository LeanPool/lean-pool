/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.FixedPointComputation

/-!
# Executable projective expression programs

The interval and jet interpreters, formula programs, and output records share
no dependency on the analytic soundness proofs or on real-valued geometry.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.FixedPoint

/-- Push a value into register zero and shift each previous register index by one. -/
def pushEnv {α : Type*} (x : α) (env : ℕ → α) : ℕ → α
  | 0 => x
  | n + 1 => env n

/-- Arithmetic expressions with rational constants and variables addressed by register index. -/
inductive Expr where
  | rational (q : ℚ)
  | var (index : ℕ)
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | sq (a : Expr)
  | inv (a : Expr)
  | sqrt (a : Expr)
  | bind (value body : Expr)
  deriving DecidableEq, Inhabited

namespace Expr

/-- Use addition syntax for an expression sum. -/
scoped instance exprAdd : Add Expr := ⟨Expr.add⟩
/-- Use subtraction syntax for an expression difference. -/
scoped instance exprSub : Sub Expr := ⟨Expr.sub⟩
/-- Use multiplication syntax for an expression product. -/
scoped instance exprMul : Mul Expr := ⟨Expr.mul⟩
/-- Use division syntax for a product with the denominator inverted. -/
scoped instance exprDiv : Div Expr := ⟨fun a b ↦ .mul a (.inv b)⟩
/-- Use natural numeral syntax for a rational constant node. -/
scoped instance exprNat (n : ℕ) : OfNat Expr n := ⟨Expr.rational n⟩

/-- Evaluate an expression with outward rounding, failing on uncertified operation domains. -/
def interval (p : ℕ) (e : Expr) (env : ℕ → Interval) : Option Interval := match e with
  | .rational q => some (Interval.rational p q.num q.den)
  | .var i => some (env i)
  | .neg a => (interval p a env).map Interval.neg
  | .add a b => (interval p a env).bind fun x ↦ (interval p b env).map (Interval.add x)
  | .sub a b => (interval p a env).bind fun x ↦ (interval p b env).map (Interval.sub x)
  | .mul a b => (interval p a env).bind fun x ↦ (interval p b env).map (Interval.mul p x)
  | .sq a => (interval p a env).map (Interval.sq p)
  | .inv a => (interval p a env).bind fun x ↦ if x.invCheck then some (Interval.inv p x) else none
  | .sqrt a => (interval p a env).bind fun x ↦ if x.sqrtCheck then some (Interval.sqrt p x) else
      none
  | .bind a b => (interval p a env).bind fun x ↦ interval p b (pushEnv x env)

/-- Evaluate an expression on interval second-order jets, checking the domains of operations. -/
def jet (p : ℕ) (e : Expr) (env : ℕ → Jet) : Option Jet := match e with
  | .rational q => some (Jet.const p (Interval.rational p q.num q.den))
  | .var i => some (env i)
  | .neg a => (jet p a env).map Jet.neg
  | .add a b => (jet p a env).bind fun x ↦ (jet p b env).map (Jet.add x)
  | .sub a b => (jet p a env).bind fun x ↦ (jet p b env).map (Jet.sub x)
  | .mul a b => (jet p a env).bind fun x ↦ (jet p b env).map (Jet.mul p x)
  | .sq a => (jet p a env).map (Jet.sq p)
  | .inv a => (jet p a env).bind fun x ↦ if x.v.invCheck then some (Jet.inv p x) else none
  | .sqrt a => (jet p a env).bind fun x ↦ if Jet.sqrtCheck p x then some (Jet.sqrt p x) else none
  | .bind a b => (jet p a env).bind fun x ↦ jet p b (pushEnv x env)

end Expr

/-- A sequence of arithmetic expressions with one new register per expression. -/
abbrev Program := List Expr

namespace Program

/-- Run a program on an interval environment, returning all registers when evaluation succeeds. -/
def interval (p : ℕ) : Program → (ℕ → Interval) → Option (ℕ → Interval)
  | [], env => some env
  | e :: es, env => (e.interval p env).bind fun v ↦ interval p es (pushEnv v env)

/-- Run a program on interval jets, retaining each result for later expressions. -/
def jet (p : ℕ) : Program → (ℕ → Jet) → Option (ℕ → Jet)
  | [], env => some env
  | e :: es, env => (e.jet p env).bind fun v ↦ jet p es (pushEnv v env)

end Program

end BlaschkeLebesgue.Certificates.FixedPoint

namespace BlaschkeLebesgue.Certificates.ProjectiveExpressions

open FixedPoint
open scoped FixedPoint.Expr

/-- An arithmetic program's variable node referring to a register. -/
abbrev X := Expr.var
/-- An arithmetic program's rational constant node. -/
abbrev C := Expr.rational
/-- The expression node for a square, using the specialized interval rule. -/
abbrev sq := Expr.sq
/-- The expression node for a square root. -/
abbrev rt := Expr.sqrt

/-- Four quantities computed from the deficit budgets before any spatial evaluation. -/
@[ext] structure Params (α : Type*) where
  /-- Radius factor associated to the edge deficit. -/
  ra : α
  /-- Upper bound on the separation between the edge midpoints. -/
  w : α
  /-- The obliquity that enters the averaged norm factor through `1 - c^2`. -/
  c : α
  /-- The half-width of the projective rectangle. -/
  T : α
  deriving DecidableEq, Inhabited

/-- The two activity factors and the density evaluated at a spatial point. -/
@[ext] structure Values (α : Type*) where
  /-- The unclamped allocation-gap factor. -/
  G : α
  /-- The unclamped determinant factor. -/
  D : α
  /-- The smooth completion density evaluated before activity clipping. -/
  V : α
  deriving DecidableEq, Inhabited

/-- Apply a conversion to each precomputed parameter. -/
def Params.map {α β : Type*} (f : α → β) (v : Params α) : Params β :=
  ⟨f v.ra, f v.w, f v.c, f v.T⟩

/-- Apply a conversion to the activity factors and density. -/
def Values.map {α β : Type*} (f : α → β) (v : Values α) : Values β :=
  ⟨f v.G, f v.D, f v.V⟩

/-- Register initialization for the parameter calculation from the two deficits. -/
def parameterEnv {α : Type*} (a b : α) : ℕ → α := pushEnv a (fun _ ↦ b)

/-- Register initialization from the prepared parameters and two spatial coordinates. -/
def integrandEnv {α : Type*} (p : Params α) (s t : α) : ℕ → α :=
  pushEnv p.ra (pushEnv p.w (pushEnv p.c (pushEnv p.T (pushEnv s (fun _ ↦ t)))))

/-- Extract the four precomputed parameters from the program's output registers. -/
def paramsOut {α : Type*} (env : ℕ → α) : Params α := ⟨env 1, env 0, env 7, env 2⟩
/-- Extract both activity factors and the smooth density from the output registers. -/
def valuesOut {α : Type*} (env : ℕ → α) : Values α := ⟨env 3, env 2, env 0⟩

/-- Comments list the new intermediate; indices refer to the preceding state. -/
def parameterProgram : Program := [
  X 0 + X 1, -- A; state [A,a,b]
  X 2 / (2 * (1 - X 1)), -- c; state [c,A,a,b]
  X 3 / (4 * rt (1 - X 2) * rt (1 - sq (X 0)) * rt (C (1/8) - X 1 / 16)), -- eta
  rt (4 / (3 * (2 - X 2))), -- cb; state [cb,eta,c,A,a,b]
  rt (1 - sq (X 0)), -- sb; state [sb,cb,eta,c,A,a,b]
  rt (1 - sq (X 2)), -- ee; state [ee,sb,cb,eta,c,A,a,b]
  (X 1 * X 0 - X 2 * X 3) / (X 2 * X 0 + X 1 * X 3), -- T
  rt (C (3/4) + X 7 / 4), -- ra; state [ra,T,ee,sb,cb,eta,c,A,a,b]
  rt (C (1/2) + (X 8 - X 9) / 4) -- w
]

/-- Initial state: `[ra,w,c,T,s,t]`; final outputs are `G=3,D=2,V=0`. -/
def integrandProgram : Program := [
  X 3 * X 4, -- x
  X 0 * X 6, -- y
  sq (X 1), -- xx
  sq (X 1), -- yy
  1 + (X 1 + X 0) / (1 - sq (X 6)), -- W
  rt (X 0), -- rw
  rt (C (3/4)) * rt (1 + X 3) + X 6 * rt (1 + X 2) - X 7, -- N
  X 0 / X 1 - 1, -- G
  1 - X 8 * X 2 / rt (1 + X 4), -- D
  C (47/32) * X 0 - 2 * sq (X 0), -- q(D)
  8 * sq (X 13) * X 14 * X 2 * X 0 / (X 5 * X 4) -- V
]

/-- Enclose the parameters for two input deficit intervals. -/
def paramsInterval (p : ℕ) (a b : Interval) : Option (Params Interval) :=
  (Program.interval p parameterProgram (parameterEnv a b)).map paramsOut

/-- Compute interval parameter jets from two interval deficit jets. -/
def paramsJet (p : ℕ) (a b : Jet) : Option (Params Jet) :=
  (Program.jet p parameterProgram (parameterEnv a b)).map paramsOut

/-- Enclose the activity factors and density in a spatial cell. -/
def valuesInterval (p : ℕ) (par : Params Interval) (s t : Interval) : Option (Values Interval) :=
  (Program.interval p integrandProgram (integrandEnv par s t)).map valuesOut

/-- Enclose the activity factors and density, with first and second derivatives along a path. -/
def valuesJet (p : ℕ) (par : Params Jet) (s t : Jet) : Option (Values Jet) :=
  (Program.jet p integrandProgram (integrandEnv par s t)).map valuesOut

/-- A variable jet for the first deficit when `dir` is true and a constant jet otherwise. -/
def inputA (p : ℕ) (dir : Bool) (a : Interval) : Jet := if dir then Jet.var p a else Jet.const p a
/-- A constant jet for the second deficit when `dir` is true and a variable jet otherwise. -/
def inputB (p : ℕ) (dir : Bool) (b : Interval) : Jet := if dir then Jet.const p b else Jet.var p b

/-- Enclose the parameter jets along the selected deficit axis. -/
def parameterJets (p : ℕ) (dir : Bool) (a b : Interval) : Option (Params Jet) :=
  paramsJet p (inputA p dir a) (inputB p dir b)

end BlaschkeLebesgue.Certificates.ProjectiveExpressions
