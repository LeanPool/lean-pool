/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean Integral Lattices -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

noncomputable section

namespace Theorie

open scoped BigOperators Matrix

section EuclideanRealization

variable {E : Type*} [Fintype E]

/-- Canonical integral embedding into the Euclidean edge space. -/
def integralEmbedding : (E → ℤ) →ₗ[ℤ] EuclideanSpace ℝ E where
  toFun x := WithLp.toLp 2 (fun e => (x e : ℝ))
  map_add' x y := by
    ext e
    simp
  map_smul' n x := by
    ext e
    simp

omit [Fintype E] in
@[simp] theorem integralEmbedding_apply (x : E → ℤ) (e : E) :
    integralEmbedding x e = (x e : ℝ) := rfl

omit [Fintype E] in
theorem integralEmbedding_injective :
    Function.Injective (integralEmbedding (E := E)) := by
  intro x y h
  funext e
  have he := congrArg (fun z : EuclideanSpace ℝ E => z e) h
  change (x e : ℝ) = (y e : ℝ) at he
  exact_mod_cast he

/-- Euclidean realization of an integral submodule. -/
def euclideanLattice (L : Submodule ℤ (E → ℤ)) :
    Submodule ℤ (EuclideanSpace ℝ E) :=
  L.map integralEmbedding

omit [Fintype E] in
theorem mem_euclideanLattice_iff (L : Submodule ℤ (E → ℤ))
    (x : EuclideanSpace ℝ E) :
    x ∈ euclideanLattice L ↔
      ∃ y ∈ L, integralEmbedding y = x := by
  rfl

/-- The intrinsic real span of the Euclidean lattice. -/
def euclideanSpan (L : Submodule ℤ (E → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ E) :=
  Submodule.span ℝ (euclideanLattice L : Set (EuclideanSpace ℝ E))

end EuclideanRealization

section IntegralMetric

variable {E : Type*} [Fintype E]

/-- The Euclidean scalar product of integral vectors is integral. -/
theorem integralEmbedding_inner (x y : E → ℤ) :
    inner ℝ (integralEmbedding x) (integralEmbedding y) =
      ((∑ e : E, x e * y e : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  simp [integralEmbedding_apply, Int.cast_sum, Int.cast_mul, mul_comm]

theorem integralEmbedding_inner_self_pos (x : E → ℤ) (hx : x ≠ 0) :
    0 < inner ℝ (integralEmbedding x) (integralEmbedding x) := by
  apply real_inner_self_pos.mpr
  intro h
  apply hx
  apply integralEmbedding_injective
  simpa using h

end IntegralMetric
section LatticeMetric

variable {E : Type*} [Fintype E]

/-- The scalar product of any two elements of the Euclidean lattice is integral. -/
theorem euclideanLattice_inner_integral (L : Submodule ℤ (E → ℤ))
    (x y : EuclideanSpace ℝ E)
    (hx : x ∈ euclideanLattice L) (hy : y ∈ euclideanLattice L) :
    ∃ n : ℤ, inner ℝ x y = (n : ℝ) := by
  obtain ⟨a, ha, rfl⟩ := (mem_euclideanLattice_iff L x).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_euclideanLattice_iff L y).mp hy
  exact ⟨∑ e : E, a e * b e, integralEmbedding_inner a b⟩

/-- The induced Euclidean scalar product is positive definite on the lattice. -/
theorem euclideanLattice_inner_self_pos (L : Submodule ℤ (E → ℤ))
    (x : euclideanLattice L) (hx : x ≠ 0) :
    0 < inner ℝ (x : EuclideanSpace ℝ E) (x : EuclideanSpace ℝ E) := by
  apply real_inner_self_pos.mpr
  intro h
  apply hx
  exact Subtype.ext h

/-- The integral embedding identifies the original module with its Euclidean realization. -/
def euclideanLatticeEquiv (L : Submodule ℤ (E → ℤ)) :
    L ≃ₗ[ℤ] euclideanLattice L :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨integralEmbedding x, ⟨x, x.property, rfl⟩⟩
      map_add' := by intro x y; apply Subtype.ext; exact (integralEmbedding (E
          := E)).map_add (x : E → ℤ) (y : E → ℤ)
      map_smul' := by intro n x; apply Subtype.ext; exact (integralEmbedding (E
          := E)).map_smul n (x : E → ℤ) }
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        apply integralEmbedding_injective
        exact congrArg Subtype.val h
      · intro y
        obtain ⟨x, hx, he⟩ := (mem_euclideanLattice_iff L y).mp y.property
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩)

end LatticeMetric

section DiscreteLattice

variable {E : Type*} [Finite E]

instance euclideanLattice_discrete (L : Submodule ℤ (E → ℤ)) :
    DiscreteTopology (euclideanLattice L) := by
  classical
  let := Fintype.ofFinite E
  let b := (EuclideanSpace.basisFun E ℝ).toBasis
  let D := Submodule.span ℤ (Set.range b)
  have h : (euclideanLattice L : Set (EuclideanSpace ℝ E)) ⊆ D := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_euclideanLattice_iff L x).mp hx
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨y i, rfl⟩
  let : DiscreteTopology (D : Set (EuclideanSpace ℝ E))
      := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  exact DiscreteTopology.of_continuous_injective
    (continuous_id.restrict h) (Subtype.map_injective _ Function.injective_id)

/-- The lattice regarded as a submodule of its own real span. -/
def intrinsicLattice (L : Submodule ℤ (E → ℤ)) :
    Submodule ℤ (euclideanSpan L) :=
  (euclideanLattice L).comap ((euclideanSpan L).subtype.restrictScalars ℤ)

instance intrinsicLattice_discrete (L : Submodule ℤ (E → ℤ)) :
    DiscreteTopology (intrinsicLattice L) := by
  let : DiscreteTopology (euclideanLattice L : Set (EuclideanSpace ℝ E))
      := euclideanLattice_discrete L
  exact DiscreteTopology.preimage_of_continuous_injective
    (euclideanLattice L : Set (EuclideanSpace ℝ E))
    continuous_subtype_val Subtype.val_injective

instance intrinsicLattice_isZLattice [Fintype E] (L : Submodule ℤ (E → ℤ)) :
    IsZLattice ℝ (intrinsicLattice L) := by
  have h_img : Set.image (⇑(euclideanSpan L).subtype) (intrinsicLattice L : Set (euclideanSpan L)) =
      (euclideanLattice L : Set (EuclideanSpace ℝ E)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩
  constructor
  rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff,
    Submodule.map_span, Submodule.map_top, Submodule.range_subtype, h_img]
  rfl

end DiscreteLattice

section IntrinsicEquivalence

variable {E : Type*} [Finite E]

/-- The ambient Euclidean lattice and its intrinsic realization are integrally equivalent. -/
def intrinsicLatticeEquiv (L : Submodule ℤ (E → ℤ)) :
    euclideanLattice L ≃ₗ[ℤ] intrinsicLattice L :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨⟨x.val, Submodule.subset_span x.property⟩, x.property⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro n x; rfl }
    (by
      constructor
      · intro x y h
        apply Subtype.ext
        exact congrArg (fun z : intrinsicLattice L => z.val.val) h
      · intro y
        refine ⟨⟨y.val.val, y.property⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        rfl)

/-- Integral equivalence from the original module to its intrinsic Euclidean lattice. -/
def integralIntrinsicEquiv (L : Submodule ℤ (E → ℤ)) :
    L ≃ₗ[ℤ] intrinsicLattice L :=
  (euclideanLatticeEquiv L).trans (intrinsicLatticeEquiv L)

/-- The integral rank equals the dimension of the intrinsic real span. -/
theorem integral_rank_eq_euclidean_finrank (L : Submodule ℤ (E → ℤ)) :
    Module.finrank ℤ L = Module.finrank ℝ (euclideanSpan L) := by
  classical
  let := Fintype.ofFinite E
  calc
    Module.finrank ℤ L = Module.finrank ℤ (intrinsicLattice L) :=
      (integralIntrinsicEquiv L).finrank_eq
    _ = Module.finrank ℝ (euclideanSpan L) :=
      ZLattice.rank ℝ (intrinsicLattice L)

end IntrinsicEquivalence

end Theorie

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {E : Type*} [Fintype E]

/-- The zero integral lattice has an actual empty integral basis. -/
def zeroIntegralBasis : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℤ (E → ℤ)) := by
  exact Module.Basis.empty (⊥ : Submodule ℤ (E → ℤ))

omit [Fintype E] in
/-- The zero integral lattice has rank zero. -/
theorem zeroIntegralLattice_finrank :
    Module.finrank ℤ (⊥ : Submodule ℤ (E → ℤ)) = 0 := by
  rw [Module.finrank_eq_card_basis (zeroIntegralBasis (E := E))]
  simp

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux

/-- Any transition matrix between integral bases with a common finite index is unimodular. -/
theorem integralBasis_toMatrix_det_isUnit {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℤ M]
    (p q : Module.Basis ι ℤ M) : IsUnit (p.toMatrix q).det := by
  exact Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip p q)

/-- The determinant of an integral basis transition is one or minus one. -/
theorem integralBasis_toMatrix_det_sign {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℤ M]
    (p q : Module.Basis ι ℤ M) :
    (p.toMatrix q).det = 1 ∨ (p.toMatrix q).det = -1 := by
  exact Int.isUnit_iff.mp (integralBasis_toMatrix_det_isUnit p q)

/-- The squared determinant of an integral basis transition is one. -/
theorem integralBasis_toMatrix_det_sq {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℤ M]
    (p q : Module.Basis ι ℤ M) : (p.toMatrix q).det ^ 2 = 1 := by
  rcases integralBasis_toMatrix_det_sign p q with h | h <;> rw [h] <;> norm_num

end Theorie.Reseaux
