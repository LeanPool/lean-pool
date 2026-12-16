/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.Frame
public import LeanPool.BealConjecture.Klein.Params
public import LeanPool.BealConjecture.IntegerDifference
public import Mathlib.Data.Nat.Factorial.Basic
import LeanPool.BealConjecture.Tactic.InlineNat

/-!
# Certificates eliminating candidate invariant tuples

This file gives the checker only. For its mathematical justification see
`Conclude`, and for the data and actual checks see `Verify`.

We use `inline_nat` on a few hot functions for kernel efficiency, with associated
(definitional) equality proofs.
-/

@[expose] public section

namespace OAI.NumberTheory.Beal.Klein.Elimination

/-- Frame coordinate chart for the candidate tuple. -/
structure Chart where
  /-- The `A` parameter of `Chart`, of type `Form Diff`. -/
  A : Form Diff
  /-- The `d` parameter of `Chart`, of type `Diff`. -/
  d : Diff

/-- The main form for the Klein finite exclusion, given by `inline_nat [] InvData.mainForm`. -/
noncomputable def mainForm : InvData Diff → Diff → Diff → Form Diff :=
  inline_nat [] InvData.mainForm

theorem mainForm_eq : mainForm = InvData.mainForm := by inline_nat_rfl

/-- The nonzero for the Klein finite exclusion, given by `!(x.equal 0)`. -/
def nonzero (x : Diff) : Bool := !(x.equal 0)

/-- The select of type `Chart` used in the Klein finite exclusion. -/
noncomputable def select (a : InvData Diff) : Chart :=
  bif nonzero a.m then ⟨mainForm a 1 0, a.m⟩
  else bif nonzero a.j then ⟨mainForm a 0 1, a.j⟩
  else ⟨a.sideForm, a.n⟩

/-- The divides for the Klein finite exclusion, given by `b.mag % a.mag == 0`. -/
def divides (a b : Diff) : Bool := b.mag % a.mag == 0

/-- Test: on `z/r` in chart coordinates, are `K/s`, `h/s`, `T/s` all integral? -/
def testSpec (c : Chart) (z : Vec Diff) (r s : Diff) : Bool :=
  divides (r^4 * s) (-3 * c.A.q z) &&
  divides (c.d^2 * r^6 * s) (c.A.h z) &&
  divides (9 * c.d^6 * r^14 * s) (12 * c.A.t9 z)

/-- The test for the Klein finite exclusion, given by `inline_nat [] testSpec`. -/
noncomputable def test : Chart → Vec Diff → Diff → Diff → Bool :=
  inline_nat [] testSpec

theorem test_eq : test = testSpec := by inline_nat_rfl

/-- Small primes only; bound 400 since primes here are <160000. -/
def prime (p : ℕ) : Bool :=
  let k := min (p-1) 400
  decide (2 ≤ p ∧ p < (k+1)^2 ∧ p.Coprime k.factorial)

/-- Obstruction using a good prime, away from 2, 3 and 7. -/
noncomputable def good (c : Chart) (p : ℕ) (z : Vec Diff) : Bool :=
  prime p && decide (5 ≤ p ∧ p ≠ 7) &&
  test c z 1 p && !(test c z p 1)

/-- A triple of vectors, given by columns of `P/r` in chart coordinates. -/
structure Triple where
  /-- The p of `Triple`, of type `Mat Diff`. -/
  P : Mat Diff
  /-- The r of `Triple`, of type `Diff`. -/
  r : Diff

/-- Test that the columns would belong to Gamma and have a given volume n/d. -/
noncomputable def basis (c : Chart) (T : Triple) (n d : Diff) : Bool :=
  nonzero T.r &&
  (c.d * T.P.det * d).equal (T.r^3 * n) &&
  test c T.P.a T.r 1 &&
  test c T.P.b T.r 1 &&
  test c T.P.c T.r 1

/-- The mul vec for the Klein finite exclusion, given by `inline_nat [] Mat.mulVec`. -/
noncomputable def mulVec : Mat Diff → Vec Diff → Vec Diff :=
  inline_nat [] Mat.mulVec

theorem mulVec_eq : mulVec = Mat.mulVec := by inline_nat_rfl

/-- For a prime p, try all nonzero column combinations mod p. -/
noncomputable def blocked (c : Chart) (T : Triple) (p : ℕ) : Bool :=
  let r := List.range p
  r.all fun x => r.all fun y => r.all fun z =>
    (x == 0 && y == 0 && z == 0) ||
    !(test c (mulVec T.P ⟨x,y,z⟩) (T.r * p) 1)

/-- Obstruction to the existence of a volume-one triple: certify a triple with
volume divisible by p but p-blocked. -/
noncomputable def obstruction (c : Chart) (T : Triple) (p : ℕ) (n d : ℤ) : Bool :=
  prime p && decide (n ≠ 0 ∧ (p:ℤ) ∣ n ∧ ¬ (p:ℤ) ∣ d) &&
  basis c T n d && blocked c T p

/-- The form eq of type `Bool` used in the Klein finite exclusion. -/
def formEq (a b : Form Diff) : Bool :=
  a.xxxx.equal b.xxxx && a.xxxy.equal b.xxxy && a.xxxz.equal b.xxxz &&
  a.xxyy.equal b.xxyy && a.xxyz.equal b.xxyz && a.xxzz.equal b.xxzz &&
  a.xyyy.equal b.xyyy && a.xyyz.equal b.xyyz && a.xyzz.equal b.xyzz &&
  a.xzzz.equal b.xzzz && a.yyyy.equal b.yyyy && a.yyyz.equal b.yyyz &&
  a.yyzz.equal b.yyzz && a.yzzz.equal b.yzzz && a.zzzz.equal b.zzzz

/-- The pullback for the Klein finite exclusion, given by `inline_nat [] Form.pull`. -/
noncomputable def pull : Form Diff → Mat Diff → Form Diff :=
  inline_nat [] Form.pull

theorem pull_eq : pull = Form.pull := by inline_nat_rfl

/-- Reduction to one of the models for the final box search. -/
noncomputable def box (c : Chart) (T : Triple) (b : Box) : Bool :=
  basis c T 1 b.d && blocked c T 2 && blocked c T 3 &&
  formEq ((pull c.A T.P).scale b.g) (b.A.cast.scale (T.r^4))

/-- The witness alternatives checked by the Klein elimination procedure. -/
inductive Cert where
  | good (p : ℕ) (z : Vec Diff)
  | obstruction (T : Triple) (p : ℕ) (n d : ℤ)
  | box (T : Triple) (i : ℕ)

/-- Check the alternative encoded in a Klein certificate against the chart. -/
noncomputable def method (c : Chart) : Cert → Bool
  | .good p z => good c p z
  | .obstruction T p n d => obstruction c T p n d
  | .box T i => boxes[i]?.any (box c T)

/-- The verify for the Klein finite exclusion, given by `let c := select a.cast nonzero c.d &&
  method c cert`. -/
noncomputable def verify (a : InvData ℤ) (cert : Cert) : Bool :=
  let c := select a.cast
  nonzero c.d && method c cert

/-- Verifier goal. -/
def Verified : Prop :=
  ∀ a ∈ candidates, ∃ cert, verify a cert = true

end OAI.NumberTheory.Beal.Klein.Elimination
