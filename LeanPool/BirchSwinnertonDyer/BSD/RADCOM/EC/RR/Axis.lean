/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Coh
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.PowX
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare.Consequences

/-!
# Axial divisor steps in width RR

We isolate a few elliptic inputs still to be provided:

* polarized (projective) and origin Cartier (#23),
* pullback by prime-to-char scalar injective on H,
  and existence of nontrivial doubles (#29).

We specialize Euler characteristic divisor rule and pullback injectivity
for finite powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

/-- Elliptic geometry inputs. -/
class EllInput : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A] :
    (E.X A).Projective

  cartier (E : Curve) {F : Type} [Field F] [E.Smooth F] (Y : Space F) :
    ((E.X F).prod Y).Cartier ((fst ..).comap (E.sz F))

  injective {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {ι : Type} [Finite ι] {c : ι → Color}
    (L : Line (E.powX F c)) (n : ℤ) (hn : (n:F) ≠ 0) (q : ℕ) :
    Function.Injective (L.Hpull (n • 𝟙 _) q)

  nonzero_double (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    ∃ b : pt F ⟶ E.X F, (2 : ℕ) • b ≠ 0

attribute [local instance] EllInput.projective

-- powX abbrev, avoid instance; use letI locally.
variable {ι : Type} (E : Curve) {F : Type} [Field F] (c : ι → Color)

/-- The curve factor of color `c j` at index `j`. -/
abbrev coord (j : ι) : Curve := (c j).curve E
/-- The coloring restricted to the indices other than `j`. -/
abbrev tailColor (j : ι) : {i // i ≠ j} → Color := fun i => c i

/-- Insert a constant in one coordinate. -/
def insertAxis (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.powX F (tailColor c j) ⟶ E.powX F c :=
  piInsert (fun i => (coord E c i).X F) j (toPt _ ≫ b)

lemma insertAxis_self (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    insertAxis E c j b ≫ E.axis F c j = toPt _ ≫ b :=
  Hom.ext _ _ fun x => piInsert_same (fun i => (coord E c i).X F) j (toPt _ ≫ b) x

lemma insertAxis_ne (j : ι) (b : pt F ⟶ (coord E c j).X F) {i} (hi : i ≠ j) :
    insertAxis E c j b ≫ E.axis F c i = E.axis F (tailColor c j) ⟨i,hi⟩ :=
  Hom.ext _ _ fun x => piInsert_ne (fun i => (coord E c i).X F) j (toPt _ ≫ b) x hi

variable [E.Smooth F]

/-- Line of an axial divisor x_j = b. -/
def wall (j : ι) (b : pt F ⟶ (coord E c j).X F) : Line (E.powX F c) :=
  ((coord E c j).theta F).pull (E.axis F c j - toPt _ ≫ b)

lemma wall_zero (j : ι) : wall (F := F) E c j 0 = E.axisLine F c j := by
  rw [wall, Hom.comp_zero, sub_zero]; rfl

variable [Finite ι] {E c}

variable [IsAlgClosed F]

end OAI.NumberTheory.BSD.RADCOM.RRAux
