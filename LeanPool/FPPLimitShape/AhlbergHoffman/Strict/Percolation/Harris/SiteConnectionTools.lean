/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/SiteConnectionTools.lean, used under the Apache License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Probability.ProductMeasure
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.PercolationEvents
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.SitePercolationMeasure

/-!
# Site percolation: transport of connection events under the lattice symmetries of `ℤ^d`, exit
lemma, boxes

Elementary facts about site percolation on `ℤ^d` used in Cerf's two-arms argument (Cerf 2015, §10,
p. 15): the signed
coordinate permutations of `ℤ^d` as graph automorphisms of `zdGraph d`
(`LatticeModels.Site.signedPerm`, `zdGraph_adj_signedPerm`,
`zdShiftIso`) and the transport of connection events and their probabilities under them, the FKG
gluing of connections, and
the exit estimate `θ(p) ≤ Σ_{x ∈ ∂ⁱⁿΛ(n)} P(0 ⟷ x in Λ(n))` with `|∂ⁱⁿΛ(n)| ≤ 2d(2n+1)^{d−1}`.
Everything is standard
(Grimmett, *Percolation* (1999), §§1.6, 2.2).

## References

* G. Grimmett, *Percolation*, 2nd ed., Springer 1999, §1.6 (site percolation), §2.2 ((2.7): the
standard FKG gluing of
  connections).
* R. Cerf, Ann. Probab. 43 (2015) 2458–2480, arXiv:1306.3105, §10, p. 15 (where these facts are
used).
-/

noncomputable section

noncomputable section

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

variable {V W : Type*}

/-! ### Automorphisms of `ℤ^d` -/

section ZdAut

variable {d : ℕ}

/-- Translation by `v` is an automorphism of the nearest-neighbour graph `ℤ^d`. [folklore] -/
def zdShiftIso (v : LatticeModels.Site d) : LatticeModels.zdGraph d ≃g LatticeModels.zdGraph d where
  toEquiv := LatticeModels.Site.shift v
  map_rel_iff' := by
    intro a b
    exact LatticeModels.zdGraph_adj_shift_iff v a b

/-- `zdShiftIso v x = x + v`. [folklore] -/
@[simp] theorem zdShiftIso_apply (v x : LatticeModels.Site d) : zdShiftIso v x = x + v := rfl

/-- A signed coordinate permutation `x ↦ (i ↦ ε i * x (π⁻¹ i))` with signs `ε i = ±1`, as a
bijection of `ℤ^d` (the hyperoctahedral symmetries fixing the origin). [folklore] -/
def _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.signedPerm (π : Equiv.Perm (Fin
    d)) (ε : Fin d → ℤˣ) : LatticeModels.Site d ≃ LatticeModels.Site d where
  toFun x := fun i => (ε i : ℤ) * x (π.symm i)
  invFun y := fun j => (ε (π j) : ℤ) * y (π j)
  left_inv x := by
    funext j
    simp [← mul_assoc]
  right_inv y := by
    funext i
    simp [← mul_assoc]

/-- Coordinates of a signed permutation. [folklore] -/
@[simp] theorem _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.signedPerm_apply (π
    : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : LatticeModels.Site d)
    (i : Fin d) : LatticeModels.Site.signedPerm π ε x i = (ε i : ℤ) * x (π.symm i) := rfl

/-- Coordinates of the inverse signed permutation. [folklore] -/
@[simp] theorem
  _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.signedPerm_symm_apply (π :
    Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (y : LatticeModels.Site d) (j : Fin d) : (LatticeModels.Site.signedPerm π ε).symm y j = (ε
        (π j) : ℤ) * y (π j) := rfl

/-- The inverse of a signed permutation is a signed permutation. [folklore] -/
theorem _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.signedPerm_symm (π :
    Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) :
    (LatticeModels.Site.signedPerm π ε).symm = LatticeModels.Site.signedPerm π.symm (ε ∘ π) :=
  Equiv.ext fun y => funext fun j => by simp

/-- Signed permutations are additive. [folklore] -/
theorem _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.signedPerm_add (π :
    Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x y : LatticeModels.Site d) :
    LatticeModels.Site.signedPerm π ε (x + y) = LatticeModels.Site.signedPerm π ε x +
        LatticeModels.Site.signedPerm π ε y := by
  funext i; simp [mul_add]

/-- Signed permutations map unit vectors to signed unit vectors. [folklore] -/
theorem _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.signedPerm_single (π :
    Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (i : Fin d) :
    LatticeModels.Site.signedPerm π ε (Pi.single i 1) = (ε (π i) : ℤ) • Pi.single (π i) (1 : ℤ)
        := by
  funext j
  simp only [LatticeModels.Site.signedPerm_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j (π i) with rfl | hj
  · simp
  · have : π.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    simp [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hj]

/-- Signed coordinate permutations map neighbours to neighbours. [folklore] -/
theorem zdGraph_adj_signedPerm (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) {x y :
    LatticeModels.Site d}
    (h : (LatticeModels.zdGraph d).Adj x y) :
    (LatticeModels.zdGraph d).Adj (LatticeModels.Site.signedPerm π ε x)
        (LatticeModels.Site.signedPerm π ε y) := by
  rw [LatticeModels.zdGraph_adj_iff] at h ⊢
  obtain ⟨i, h⟩ := h
  refine ⟨π i, ?_⟩
  rcases Int.units_eq_one_or (ε (π i)) with hε | hε
  · rcases h with rfl | rfl
    · left; rw [LatticeModels.Site.signedPerm_add, LatticeModels.Site.signedPerm_single, hε]; simp
    · right; rw [LatticeModels.Site.signedPerm_add, LatticeModels.Site.signedPerm_single, hε]; simp
  · rcases h with rfl | rfl
    · right
      rw [LatticeModels.Site.signedPerm_add, LatticeModels.Site.signedPerm_single, hε]
      simp [add_assoc]
    · left
      rw [LatticeModels.Site.signedPerm_add, LatticeModels.Site.signedPerm_single, hε]
      simp [add_assoc]

/-- Signed coordinate permutations are automorphisms of `ℤ^d`. [folklore] -/
def zdSignedPermIso (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) : LatticeModels.zdGraph d ≃g
    LatticeModels.zdGraph d where
  toEquiv := LatticeModels.Site.signedPerm π ε
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, zdGraph_adj_signedPerm π ε⟩
    have := zdGraph_adj_signedPerm π.symm (ε ∘ π) h
    rwa [← LatticeModels.Site.signedPerm_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        at this

/-- `zdSignedPermIso` acts by `Site.signedPerm`. [folklore] -/
@[simp] theorem zdSignedPermIso_apply (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x :
    LatticeModels.Site d) :
    zdSignedPermIso π ε x = LatticeModels.Site.signedPerm π ε x := rfl

end ZdAut

/-! ### Exit through the inner boundary; `θ ≤ P(x ⟷ ∂ⁱⁿΛ in Λ)` -/

section Exit

variable {G : SimpleGraph V} [DecidableEq V] [G.LocallyFinite]

end Exit

/-! ### Geometry of the boxes `Λ(n) ⊆ ℤ^d` -/

section ZdBox

variable {d : ℕ}

end ZdBox

end AhlbergHoffman.Strict.Percolation
