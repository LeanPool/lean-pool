/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Dense
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.KB
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.Grid
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Dense

/-! ## Detection by point-values on KB powers

We combine local-ring density on curves with density on products
(arbitrary powers). Also width lines are literally trivial upon
pull to a point.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

theorem AG.Space.Dense.sect_ext {A : Type} [CommRing A] [IsLocalRing A]
    {X : Space A} (h : X.Dense Set.univ)
    {L : Line X} {s t : X.Fn} (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (e : ∀ x : X (LR.self A), s x = t x) : s = t :=
  sub_eq_zero.mp (h.eq_zero_value (L.sects.sub_mem hs ht) fun p _ =>
    sub_eq_zero.mpr (e (value p)))

namespace Curve

variable (E : Curve) {ι : Type}

theorem dense_X_kb : (E.X KB).Dense Set.univ := by
  have := Infinite.of_injective _ (E.points KB).injective
  exact dense_of_infinite Set.infinite_univ

theorem dense_powX_kb (c : ι → Color) : (E.powX KB c).Dense Set.univ :=
  (AG.Space.Dense.pi fun i => ((c i).curve E).dense_X_kb).mono (Set.subset_univ _)

theorem width_point {F : Type} [Field F] [E.Smooth F]
    (I : OptI F) (c : ι → Color) (W : HMat ι) (p : pt F ⟶ E.powX F c) :
    (E.width I c W).pull p = 0 := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h]
  simp only [Line.pull_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [widthTerm]
  split
  · rw [Line.pull_zsmul, axisLine, ← Line.pull_comp, theta_pt, smul_zero]
  simp only [cross, poincare, Line.pull_add, Line.pull_zsmul, Line.pull_sub,
    ← Line.pull_comp, theta_pt, add_zero, sub_zero, smul_zero]

end Curve
end OAI.NumberTheory.BSD.RADCOM
