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
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Axis
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Inputs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare.Consequences

/-! # Consequences of `Coh`, `EllInput` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

attribute [local instance] EllInput.projective

lemma power_projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective :=
  Coh.projective_pi _

variable {ι : Type} (E : Curve) {F : Type} [Field F] (c : ι → Color)

variable [E.Smooth F]

variable [Finite ι] {E c}

/-- Divisor Euler rule specialized. -/
lemma euler_axis (L : Line (E.powX F c)) (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    L.euler = (L - wall E c j b).euler + (L.pull (insertAxis E c j b)).euler := by
  have := power_projective E F c
  have := power_projective E F (tailColor c j)
  let X := fun i => (coord E c i).X F
  let t : piRest X j ⟶ X j := toPt _ ≫ b
  let s : (E.powX F c).Fn := (piDiff X j t).comap ((coord E c j).sz F)
  have hs : s ∈ (wall E c j b).sects :=
    ((coord E c j).theta F).comap_mem (piDiff X j t) ((coord E c j).sz_mem F)
  exact Coh.euler_divisor L _ hs
    (cartier_piDiff X j t (EllInput.cartier _ _)) (insertAxis E c j b)
    (fun h => injective_piInsert X j t h) (piDiff_cuts X j t (fun y => Curve.Proj.z_eq_zero y))

variable [IsAlgClosed F]

/-- Concentration descent via two maps composing to a good scalar. -/
lemma concentrated_pull (L : Line (E.powX F c)) (f g : E.powX F c ⟶ E.powX F c)
    (n : ℤ) (hn : (n : F) ≠ 0) (hc : g ≫ f = n • 𝟙 _)
    {q : ℕ} (h : (L.pull f).Concentrated q) :
    L.Concentrated q := by
  have := power_projective E F c
  intro i hi
  exact Coh.of_pull L f g (hc.symm ▸ EllInput.injective L n hn i) (h i hi)

/-- Vanishing in a given degree descends under doubling. -/
lemma subsingleton_double (L : Line (E.powX F c)) {q : ℕ}
    (h : Subsingleton ((L.pull (2 • 𝟙 _)).H q)) :
    Subsingleton (L.H q) := by
  have hi := EllInput.injective L (Int.ofNat 2)
    (by simpa using (Curve.Smooth.two (E := E) (R := F)).ne_zero) q
  rw [Int.ofNat_eq_natCast, natCast_zsmul] at hi
  exact hi.subsingleton

end OAI.NumberTheory.BSD.RADCOM.RRAux
