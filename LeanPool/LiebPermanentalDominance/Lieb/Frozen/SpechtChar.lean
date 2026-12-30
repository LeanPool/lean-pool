/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.YoungSymmetrizer
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RepresentationTheory.Character

/-!
# Irreducible character of the symmetric group via the Specht left ideal

Public definition file used by the headline theorem statements in `Lieb/Frozen/`.

See Section 1.1 and Section 6.1 of `paper/paper.tex`.
-/

@[expose] public section

namespace Lieb

/-- The irreducible character `χ^p` of `S_n` associated to `p : Nat.Partition n`, defined as the
character of the left regular action on the Specht left ideal `ℂ[S_n] * c_p`. -/
noncomputable def spechtChar {n : ℕ} (p : Nat.Partition n) : Equiv.Perm (Fin n) → ℂ :=
  let c : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) := youngSymmetrizer p
  let V : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    LinearMap.range (LinearMap.mulRight ℂ c)
  let ρ : Representation ℂ (Equiv.Perm (Fin n)) V :=
    { toFun := fun σ =>
        { toFun := fun v =>
            ⟨MonoidAlgebra.single σ (1 : ℂ) * v.val,
              v.property.elim fun x hx =>
                ⟨MonoidAlgebra.single σ (1 : ℂ) * x,
                  (mul_assoc (MonoidAlgebra.single σ (1 : ℂ)) x c).trans
                    (congrArg (MonoidAlgebra.single σ (1 : ℂ) * ·) hx)⟩⟩
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun r _ => Subtype.ext (mul_smul_comm r _ _) }
      map_one' := LinearMap.ext fun v => Subtype.ext <|
        (congrArg (· * v.val) (MonoidAlgebra.one_def (R := ℂ) (M := Equiv.Perm (Fin n))).symm).trans
          (one_mul v.val)
      map_mul' := fun σ τ => LinearMap.ext fun v => Subtype.ext <|
        (congrArg (· * v.val)
          ((congrArg (MonoidAlgebra.single (σ * τ)) (one_mul (1 : ℂ)).symm).trans
            (MonoidAlgebra.single_mul_single σ τ (1 : ℂ) 1).symm)).trans
          (mul_assoc _ _ _) }
  ρ.character

end Lieb
