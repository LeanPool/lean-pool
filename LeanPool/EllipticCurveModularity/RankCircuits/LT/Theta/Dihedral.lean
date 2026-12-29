/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Whit.Occurs
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Transfer

/-! # The dihedral occurrence interface -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter

open scoped Classical in
/-- The interface asserting an occurrence statement for finite-order idele characters of quadratic
extensions of totally complex fields. -/
class Dihedral : Prop where
  occurs {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) (two : t.d = 2) (tc : AllComplex K)
    (χ : (Ade L)ˣ →* ℂ) (cont : Continuous χ) (fin : (Set.range χ).Finite)
    (prin : ∀ a, χ (Ade.diagU a) = 1)
    (nt : ∃ u, t.NAU u = 1 ∧ χ u ≠ 1)
    (res : ∀ᶠ p in cofinite, ∀ v : Spot K (some p),
      χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1) :
    ∃ S ∈ (cofinite : Filter Nat.Primes), ∃ z : Tones K,
      Occurs S 1 z ∧
      ∀ p ∈ S, ∀ (v : Spot K (some p)) (w : Spot L (some p)), w.under t.i = v →
        z p v = if t.Split v then χ w.P + (χ w.P)⁻¹ else 0

end OAI.NumberTheory.RankCircuits.LT
