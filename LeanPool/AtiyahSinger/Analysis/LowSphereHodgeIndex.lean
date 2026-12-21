/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.RepresentationRingRestriction
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeIndex

/-!
# The rotation-sphere and reflection-circle de Rham indices

Public module ID: M0795.

AR01: the genuine even-to-odd round de Rham operator has SO(2)-equivariant
index two on S2 and O(1)-equivariant index one minus the determinant line on S1.
The special orthogonal group is mathlib's original matrix subgroup, with its
subspace topology and native inclusion into the orthogonal group.

Restriction keeps the same smooth operator, kernel and range quotient. Its
analytic index uses the actual precomposed finite representations on those
same carriers and agrees with representation-ring restriction.
The arbitrary-coordinate characterization
retains explicit intertwining on that same kernel and quotient-cokernel.
Thus the SO(2) index is not merely a renamed restriction of a virtual class.

Sources: Atiyah--Singer, The Index of Elliptic Operators I, Section 8,
printed p.524, verifies these two low-dimensional cases. The Hodge index
calculation is also discussed in Lawson--Michelsohn, Spin Geometry, III.9,
pp.211--212. Restriction of the actual actions is a standard supplementary
argument, not a separately numbered theorem in those sources. The sphere
top class carries det for the full O(2); it becomes trivial only after
restriction to SO(2). No cancellation in R(O(2)) is performed.
-/

@[expose] public noncomputable section

namespace AtiyahSinger


/-- The native special orthogonal group inherits its topological group structure from O(r). -/
instance isTopologicalGroup_specialOrthogonalGroup (r : ℕ) :
    IsTopologicalGroup (Matrix.specialOrthogonalGroup (Fin r) ℝ) := by
  let h : Matrix.specialOrthogonalGroup (Fin r) ℝ ≤ Matrix.orthogonalGroup (Fin r) ℝ :=
    fun _ hA ↦ hA.1
  exact Topology.IsInducing.isTopologicalGroup
    (G := Matrix.orthogonalGroup (Fin r) ℝ)
    (H := Matrix.specialOrthogonalGroup (Fin r) ℝ) (Submonoid.inclusion h)
    (Topology.IsEmbedding.inclusion h).isInducing

/-- The standard SO(r) to O(r) inclusion is the same underlying real matrix. -/
def specialOrthogonalGroupInclusion (r : ℕ) :
    Matrix.specialOrthogonalGroup (Fin r) ℝ →ₜ* Matrix.orthogonalGroup (Fin r) ℝ where
  toMonoidHom := Submonoid.inclusion (fun _ hA ↦ hA.1)
  continuous_toFun := continuous_subtype_val.subtype_mk (fun A ↦ A.prop.1)

attribute [local instance] orthogonalSphereEvenFormsAddCommGroup
  orthogonalSphereOddFormsAddCommGroup

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The actual sphere de Rham index with its kernel and quotient actions precomposed by φ. -/
def restrictedOrthogonalSphereDeRhamIndex (r : ℕ)
    (φ : H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ) : RepresentationGrothendieckGroup H :=
  let kernel := (exists_orthogonalSphereHodgeKernelRepresentation r).choose
  let cokernel := (exists_orthogonalSphereHodgeCokernelRepresentation r).choose
  finiteRepresentationClass (kernel.restrict φ) - finiteRepresentationClass (cokernel.restrict φ)

omit [IsTopologicalGroup H] in
/-- Any finite coordinates intertwining the same restricted kernel and cokernel actions
give the index. -/
theorem restrictedOrthogonalSphereDeRhamIndex_eq (r : ℕ)
    (φ : H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ)
    (ρ τ : FiniteContinuousRepresentation H)
    (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (positiveHodgeDirac (orthogonalSphereRoundMetric r)))
    (f : (Fin τ.dimension → ℂ) ≃ₗ[ℂ]
      PositiveHodgeCokernel (orthogonalSphereRoundMetric r))
    (he : ∀ (a : H) (v : Fin ρ.dimension → ℂ),
      (e (ρ.representation a v)).val =
        orthogonalSphereEvenFormRepresentation r (φ a) (e v).val)
    (hf : ∀ (a : H)
        (v : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r)),
      f (τ.representation a
          (f.symm ((positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ v))) =
        (positiveHodgeDirac (orthogonalSphereRoundMetric r)).range.mkQ
          (orthogonalSphereOddFormRepresentation r (φ a) v)) :
    restrictedOrthogonalSphereDeRhamIndex r φ =
      finiteRepresentationClass ρ - finiteRepresentationClass τ := by
  let kernel := exists_orthogonalSphereHodgeKernelRepresentation r
  let cokernel := exists_orthogonalSphereHodgeCokernelRepresentation r
  let ρ₀ := kernel.choose.restrict φ
  let τ₀ := cokernel.choose.restrict φ
  let e₀ := kernel.choose_spec.choose
  let f₀ := cokernel.choose_spec.choose
  have hρ := ρ₀.isEquivalent_of_embedded_coordinates ρ e₀ e Subtype.val Subtype.val_injective
    (fun a u ↦ orthogonalSphereEvenFormRepresentation r (φ a) u)
    (fun a v ↦ kernel.choose_spec.choose_spec (φ a) v) he
  let range := (positiveHodgeDirac (orthogonalSphereRoundMetric r)).range
  have hτ := τ₀.isEquivalent_of_quotient_coordinates τ f₀ f range.mkQ range.mkQ_surjective
    (fun a u ↦ orthogonalSphereOddFormRepresentation r (φ a) u)
    (fun a v ↦ cokernel.choose_spec.choose_spec (φ a) v) hf
  exact congrArg₂ (· - ·) (finiteRepresentationClass_eq_of_isEquivalent ρ₀ ρ hρ)
    (finiteRepresentationClass_eq_of_isEquivalent τ₀ τ hτ)

omit [IsTopologicalGroup H] in
/-- Restricting the actual kernel and cokernel actions agrees with
representation-ring restriction. -/
theorem restrictedOrthogonalSphereDeRhamIndex_eq_restriction (r : ℕ)
    (φ : H →ₜ* Matrix.orthogonalGroup (Fin r) ℝ) :
    restrictedOrthogonalSphereDeRhamIndex r φ =
      representationRestrictionRingHom φ (orthogonalSphereDeRhamIndex r) := by
  /- Both analytic-index definitions use the same original finite coordinates
  on the kernel and smooth quotient-cokernel. The restricted definition changes
  only the group action, by precomposing each with φ. The established generator
  formula for representationRestriction sends each original finite class to
  exactly that precomposed representation, retaining its dimension, coordinates
  and joint continuity. The restriction ring homomorphism is the same additive
  restriction map; its preservation of subtraction gives the displayed equality.
  The preceding coordinate theorem supplies its actual analytic interpretation. -/
  -- Restriction sends each finite representation class to its precomposed class.
  have h (ρ τ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ)) :
      finiteRepresentationClass (ρ.restrict φ) - finiteRepresentationClass (τ.restrict φ) =
        representationRestriction φ
          (finiteRepresentationClass ρ - finiteRepresentationClass τ) := by
    rw [map_sub, representationRestriction_finiteClass, representationRestriction_finiteClass]
  exact h (exists_orthogonalSphereHodgeKernelRepresentation r).choose
    (exists_orthogonalSphereHodgeCokernelRepresentation r).choose

/-- Rotation of S2 by the native SO(2) group has actual de Rham index two. -/
theorem specialOrthogonalTwoSphereDeRhamIndex_eq_two :
    restrictedOrthogonalSphereDeRhamIndex 2 (specialOrthogonalGroupInclusion 2) = 2 := by
  /- Stage 1: the full O(2) index on the same round S2 operator is the sum of
  its trivial degree-zero line and its determinant top-degree line, by the
  established sphere Hodge calculation. Its top action is not trivial on O(2).
  Stage 2: restrict both actual kernel and quotient representations through the
  native SO(2) inclusion, using the explicit analytic restriction comparison.
  Every included matrix has determinant one by its original subtype condition,
  so the restricted determinant representation is exactly the trivial line.
  The existing representation-ring unit and sum laws yield two units.
  No orientation-reversing element is silently included in the acting group. -/
  -- Restrict the same full orthogonal index along the original matrix inclusion.
  rw [restrictedOrthogonalSphereDeRhamIndex_eq_restriction,
    orthogonalSphereDeRhamIndex_eq_one_add_det 2 (by decide)]
  have hdet : FiniteContinuousRepresentation.IsEquivalent
      ((orthogonalDeterminantRepresentation 2).restrict (specialOrthogonalGroupInclusion 2))
      (FiniteContinuousRepresentation.trivial (G :=
        Matrix.specialOrthogonalGroup (Fin 2) ℝ)) := by
    refine ⟨ContRepresentation.Equiv.mk (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) ?_⟩
    intro A
    ext v i
    have hA : A.val.det = 1 := A.property.2
    change (A.val.det : ℂ) * v i = v i
    rw [hA, Complex.ofReal_one, one_mul]
  -- The determinant line becomes the actual trivial line, whose class is the ring unit.
  have hclass : representationRestrictionRingHom (specialOrthogonalGroupInclusion 2)
      (finiteRepresentationClass (orthogonalDeterminantRepresentation 2)) = 1 := by
    change representationRestriction (specialOrthogonalGroupInclusion 2)
      (finiteRepresentationClass (orthogonalDeterminantRepresentation 2)) = _
    rw [representationRestriction_finiteClass,
      finiteRepresentationClass_eq_of_isEquivalent _ _ hdet]
    rfl
  simp only [even_two, Even.neg_pow, one_pow, one_mul, map_add, map_one, hclass]
  norm_num

/-- Reflection of S1 by O(1) has actual de Rham index one minus its determinant line. -/
theorem orthogonalCircleDeRhamIndex_eq_one_sub_det :
    orthogonalSphereDeRhamIndex 1 =
      1 - finiteRepresentationClass (orthogonalDeterminantRepresentation 1) := by
  /- For the original circle action diag(a,1), the even harmonic kernel is
  the trivial H0 line and the odd harmonic quotient-cokernel is the determinant
  H1 line. The actual Hodge and quotient maps already intertwine these actions.
  Specialize the full sphere index formula to r=1; its sign is minus one.
  Thus reflection contributes minus one on H1, and subtraction gives 1-det
  in R(O(1)). This is the source's sign representation ξ, with no replacement
  by an action carrying only the same ordinary dimension. -/
  -- The odd top-degree line contributes with its actual negative Euler sign.
  simpa only [pow_one, neg_one_mul, sub_eq_add_neg] using
    orthogonalSphereDeRhamIndex_eq_one_add_det 1 (by decide)

end AtiyahSinger
