/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Space
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.BandBasis

/-! # Consequences of `BandBasis` -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve

variable (E : Curve)

namespace Lattes

variable {R S : Type*} [CommRing R] [CommRing S]

@[expose] section

/-- Duplication quartic. -/
def num (x u : R) : R := (x ^ 2 - E.a * u ^ 2) ^ 2 - 8 * E.b * x * u ^ 3

end

end Lattes

open AG AG.Space

variable (A : Type) [CommRing A] {B : Type} [CommRing B] (n : ℕ)

end Curve

namespace Curve

variable (E : Curve) (A : Type) [CommRing A]

variable [E.Smooth A] {n : ℕ}

def bandEquiv (hn : 0 < n) : (Fin n → A) ≃ₗ[A] (n • E.theta A).sects :=
  LinearEquiv.ofBijective (E.bandBundle A n) (by
    constructor
    · intro c c' h
      exact BandBasis.injective E A n (congrArg Subtype.val h)
    · intro s
      obtain ⟨c,h⟩ := BandBasis.surj E A hn s.property
      exact ⟨c, Subtype.ext h⟩)

lemma bandEquiv_apply (hn : 0 < n) (c : Fin n → A) :
    E.bandEquiv A hn c = E.bandBundle A n c := by rfl

end Curve
end OAI.NumberTheory.BSD.RADCOM
