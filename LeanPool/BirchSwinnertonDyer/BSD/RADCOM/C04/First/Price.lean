/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Gal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Fields
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.Hartley
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Fields.Consequences

/-!
# First tape packet prices

Upper bound uses the price of a small field when taking all colors over a
fixed color there. Lower bound allows changing representatives when passing
to limits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open Tape OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

/-- The sum of `rdLog F` and the logarithm of the absolute degree of `F`. -/
def fieldLog (F : NF) : ℝ := rdLog F + Real.log (absDeg F)

lemma fieldLog_nonneg (F : NF) : 0 ≤ fieldLog F :=
  add_nonneg (rdLog_nonneg F)
    (Real.log_nonneg (Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := F))))

variable (T : First) (C : ℝ)

/-- All colors. -/
def slots (d : Dim T.M) (w : ℝ) (B : Box) : T.L d w := ⨆ g, T.slot d w B g

/-- Height bounds for first-tape packets with nonnegative constant `C`, priced by the field used to
paint a row space. -/
structure Price : Prop where
  nonneg : 0 ≤ C

  /-- Paint the *same row space* on each color of a fiber, at a price
  depending on F rather than K. -/
  paint {F : NF} [IsGalois ℚ F] (hF : NF.imag ≤ F) (hK : F ≤ T.K)
      (g : Gal(F/ℚ)) {d : Dim T.M} {B : Box} {w s : ℝ}
      (hw : B.mass ≤ w)
      (hs : 0 ≤ s)
      {S : ℝ → Row d} (hS : Portrait T.K B.h S)
      (hbound : ∀ u ∈ Set.Ioc 0 B.h, ∃ (e : Dim T.M) (A : IMat e d),
        A.Small T.K s ∧ ∀ᶠ i in limFilter, A.row i = S u i) :
    let x := ⨆ σ, ⨆ (_ : NF.restrictGal hK σ = g), T.paint w B σ S
    (T.arith d w).eht x ≤ ENNReal.ofReal
      (len x * B.avgNu * (w+s + C * B.h * (fieldLog F + Real.log (2/B.ell))))

  /-- Wide lower bound for homogeneous subcuts of slots. -/
  lower {d : Dim T.M} {B : Box} {w : ℝ}
      (p : Nat.Primes) (hp : Unram T.K p)
      (hw : 2 * B.h * lg p < w)
      {x : T.L d w}
      (hhom : ∀ I ≤ B.band,
        I.ell / B.ell * len x ≤ len (x ⊓ T.slots d w (B.withBand I)))
      (y : T.L d w) :
    ENNReal.ofReal ((w - 2 * B.h * lg p) * B.avgNu * len x) ≤
      (T.arith d w).eht y + ENNReal.ofReal (2 * w * B.nuHi * dist x y)

end OAI.NumberTheory.BSD.RADCOM.First
