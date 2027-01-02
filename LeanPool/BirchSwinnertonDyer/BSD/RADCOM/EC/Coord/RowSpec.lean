/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Gauge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.Green
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Error
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.RowCut
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band.Consequences

/-! # Specification of global jet rows -/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable (E : Curve)

open OAI.NumberTheory.RankCircuits.EC (Pt)
open scoped Matrix

/-- Arithmetic part. -/
structure JetRowsInt (F : NF) (S : Finset Nat.Primes) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  unit : IsUnit J
  integral (i j) : IsIntegral ℤ (J i j)
  field (i j) : J i j ∈ F
  det_abs {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p)) : v.abs J.det = 1

theorem JetRowsInt.one (F : NF) (S : Finset Nat.Primes) (n : ℕ) :
    E.JetRowsInt F S (1 : Matrix (Fin n) (Fin n) KB) where
  unit := isUnit_one
  integral i j := by
    rw [Matrix.one_apply]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  field i j := by rw [Matrix.one_apply]; split <;> simp
  det_abs _ _ _ := by simp

/-- Proper prefixes encode jet vanishing; final row to complete a basis. -/
structure JetRowsFlag (P : E.Point KB) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  unit : IsUnit J
  van {k : ℕ} (hk : k < n) (x) :
    cutRows k J *ᵥ x = 0 ↔ E.Van P.toProj k (E.bandSec KB n x)

/-- Estimates. Second cost includes the peak improvement. -/
structure JetRowsArch (P : E.Point KB) (C D : ℝ) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  bound (v : Abs none) (i j) :
    v.abs (J i j) ≤ Real.exp (n * E.height P + C * jetErr n i.val + D * √n)
  peak {σ : Emb KB none} {a : Pt} {B c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {x : Fin n → KB}
      (h : ∀ Q : E.Point KB,
        (n • E.theta KB).size σ.av (E.bandSec KB n x) Q.toProj ≤
          B * Real.exp (-c * n * dist (E.arch σ Q) a ^ 2))
      (i : Fin n) :
    σ.av.abs ((J *ᵥ x) i) ≤ B * Real.exp
      (-c * n * dist (E.arch σ P) a ^ 2 +
        n * E.height P + C * jetErr n i.val + D * √n)

/-- For every rational point and size, there is a jet row matrix satisfying the integrality, flag
and archimedean conditions. -/
@[expose] def JetDOK (C D : ℝ) (F : NF) (S : Finset Nat.Primes) : Prop :=
  ∀ P ∈ E.rational F, ∀ n, ∃ J : Matrix (Fin n) (Fin n) KB,
    E.JetRowsInt F S J ∧ E.JetRowsFlag P J ∧ E.JetRowsArch P C D J

/-- For all number fields and finite prime sets, `JetDOK` holds with constant `C` and some
nonnegative `D`. -/
@[expose] def JetCOK (C : ℝ) : Prop :=
  ∀ (F : NF) (S : Finset Nat.Primes), ∃ D : ℝ, 0 ≤ D ∧ E.JetDOK C D F S

end OAI.NumberTheory.BSD.RADCOM.Curve

namespace OAI.NumberTheory.BSD.RADCOM

/-- Every curve has a nonnegative constant `C` for which the jet row property `JetCOK` holds. -/
class JetRowThm : Prop where
  exists_jetRows (E : Curve) : ∃ C : ℝ, 0 ≤ C ∧ E.JetCOK C

end OAI.NumberTheory.BSD.RADCOM
