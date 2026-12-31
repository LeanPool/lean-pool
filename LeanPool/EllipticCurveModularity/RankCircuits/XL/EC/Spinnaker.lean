/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Beacon
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Reef.Ledge

/-! # The 3-5 switching hypothesis -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef Gal
open Nat (Primes)

/-- Some adequate mod `p` representation is realized by the curve `E`. -/
def Clear (p : Primes) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ V : GRep p, Realizes E V ∧ V.Adequate

/-- The prime number 3. -/
abbrev p3 : Primes := ⟨3,by decide⟩
/-- The prime number 5. -/
abbrev p5 : Primes := ⟨5,by decide⟩

/-- The hypotheses of the 3-5 switch: a companion curve with the same mod 5 representation, and
exceptional cases. -/
class Spinnaker : Prop where
  /-- The 3–5 switch itself. -/
  turn {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] {V : GRep p5} :
    Realizes E V → ∃ D : WeierstrassCurve ℚ,
      D.IsShortNF ∧ D.IsElliptic ∧ Clear p3 D ∧
        ∃ W : GRep p5, Realizes D W ∧ W.bar = V.bar
  /-- Exceptional cases. -/
  light {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] :
    ¬ Clear p3 E → ¬ Clear p5 E → Beacon E

end OAI.NumberTheory.RankCircuits.XL.EC
