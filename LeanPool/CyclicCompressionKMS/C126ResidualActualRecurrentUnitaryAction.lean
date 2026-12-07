/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ResidualSourceCovariance
public import LeanPool.CyclicCompressionKMS.C126RecurrentFaithfulMixture

/-!
# C126: residual-source action on the actual recurrent space

The recurrent space is the supremum of ranges of all actual PSD
trace-one fixed matrices. Its inclusion is constructed from an
orthonormal basis. Recurrent invariance is a conclusion.

The proof uses rectangular physical covariance at a source-stabilizing
unitary. The two full-space equations for UC are the two ordinary unitary
identities. Adjoint covariance follows from forward covariance and these
identities. The statement concerns the pointwise action on the recurrent
space.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace C126ResidualActualRecurrentUnitaryAction

open C126RecurrentFaithfulMixture

variable {C : Type*} [Fintype C] [DecidableEq C]

/-! ## Inverse covariance and transport of every stationary density -/

theorem conjugate_cancel_left (U X : Op C) (hUL : Uᴴ * U = 1) :
    Uᴴ * (U * X * Uᴴ) * U = X := by
  calc
    _ = (Uᴴ * U) * X * (Uᴴ * U) := by
      simp only [Matrix.mul_assoc]
    _ = X := by simp only [hUL, Matrix.one_mul, Matrix.mul_one]

theorem conjugate_cancel_right (U X : Op C) (hUR : U * Uᴴ = 1) :
    U * (Uᴴ * X * U) * Uᴴ = X := by
  calc
    _ = (U * Uᴴ) * X * (U * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = X := by simp only [hUR, Matrix.one_mul, Matrix.mul_one]

/-- Inverse covariance is derived, not requested as extra symmetry data. -/
theorem covariance_adjoint
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hcov : ∀ X : Op C, Phi (U * X * Uᴴ) = U * Phi X * Uᴴ)
    (X : Op C) :
    Phi (Uᴴ * X * U) = Uᴴ * Phi X * U := by
  calc
    Phi (Uᴴ * X * U) =
        Uᴴ * (U * Phi (Uᴴ * X * U) * Uᴴ) * U :=
      (conjugate_cancel_left U (Phi (Uᴴ * X * U)) hUL).symm
    _ = Uᴴ * Phi (U * (Uᴴ * X * U) * Uᴴ) * U := by
      rw [hcov (Uᴴ * X * U)]
    _ = Uᴴ * Phi X * U := by
      rw [conjugate_cancel_right U X hUR]

/-- The quantified rho is an arbitrary actual stationary density. -/
theorem stationaryDensity_conjugate
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C) (hUL : Uᴴ * U = 1)
    (hcov : ∀ X : Op C, Phi (U * X * Uᴴ) = U * Phi X * Uᴴ)
    (rho : Op C) (hrho : StationaryDensity Phi rho) :
    StationaryDensity Phi (U * rho * Uᴴ) := by
  obtain ⟨hpos, htrace⟩ :=
    C126ResidualSourceCovariance.rotated_density U rho hUL hrho.1 hrho.2.1
  refine ⟨hpos, htrace, ?_⟩
  rw [hcov rho, hrho.2.2]

theorem stationaryDensity_adjoint
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hcov : ∀ X : Op C, Phi (U * X * Uᴴ) = U * Phi X * Uᴴ)
    (rho : Op C) (hrho : StationaryDensity Phi rho) :
    StationaryDensity Phi (Uᴴ * rho * U) := by
  have hUadj : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hUR
  obtain ⟨hpos, htrace⟩ :=
    C126ResidualSourceCovariance.rotated_density Uᴴ rho hUadj hrho.1 hrho.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using hpos
  · simpa only [Matrix.conjTranspose_conjTranspose] using htrace
  · rw [covariance_adjoint Phi U hUL hUR hcov rho, hrho.2.2]

/-! ## The actual range supremum, without an invariance premise -/

/-- A local generator proof. The stationary-density transport premise will be
discharged from actual physical covariance in the final actual theorem. -/
theorem recurrent_invariant_of_density_transport
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C) (hUL : Uᴴ * U = 1)
    (hdensity : ∀ rho : Op C, StationaryDensity Phi rho →
      StationaryDensity Phi (U * rho * Uᴴ)) :
    ∀ x : C → ℂ, x ∈ recurrent Phi → U *ᵥ x ∈ recurrent Phi := by
  have hle : recurrent Phi ≤ (recurrent Phi).comap U.mulVecLin := by
    change (⨆ rho : FixedDensity Phi, LinearMap.range rho.val.mulVecLin) ≤
      (recurrent Phi).comap U.mulVecLin
    refine iSup_le fun rho => ?_
    rintro y ⟨x, rfl⟩
    change U *ᵥ (rho.val *ᵥ x) ∈ recurrent Phi
    let rhoU : FixedDensity Phi :=
      ⟨U * rho.val * Uᴴ, hdensity rho.val rho.property⟩
    apply (le_iSup (fun sigma : FixedDensity Phi =>
      LinearMap.range sigma.val.mulVecLin) rhoU)
    refine ⟨U *ᵥ x, ?_⟩
    change (U * rho.val * Uᴴ) *ᵥ (U *ᵥ x) =
      U *ᵥ (rho.val *ᵥ x)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hUL, Matrix.mul_one]
  intro x hx
  exact hle hx

theorem recurrent_forward_and_adjoint
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hcov : ∀ X : Op C, Phi (U * X * Uᴴ) = U * Phi X * Uᴴ) :
    (∀ x : C → ℂ, x ∈ recurrent Phi → U *ᵥ x ∈ recurrent Phi) ∧
    (∀ x : C → ℂ, x ∈ recurrent Phi → Uᴴ *ᵥ x ∈ recurrent Phi) := by
  constructor
  · exact recurrent_invariant_of_density_transport Phi U hUL
      (stationaryDensity_conjugate Phi U hUL hcov)
  · have hUadj : (Uᴴ)ᴴ * Uᴴ = 1 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hUR
    apply recurrent_invariant_of_density_transport Phi Uᴴ hUadj
    intro rho hrho
    simpa only [Matrix.conjTranspose_conjTranspose] using
      stationaryDensity_adjoint Phi U hUL hUR hcov rho hrho

/-- Both onto equalities use an explicit adjoint preimage, not a finite-rank
dimension shortcut or a postulated onto action. -/
theorem recurrent_map_eq_and_adjoint_map_eq
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hcov : ∀ X : Op C, Phi (U * X * Uᴴ) = U * Phi X * Uᴴ) :
    (recurrent Phi).map U.mulVecLin = recurrent Phi ∧
    (recurrent Phi).map (Uᴴ).mulVecLin = recurrent Phi := by
  obtain ⟨hf, hb⟩ := recurrent_forward_and_adjoint Phi U hUL hUR hcov
  constructor
  · apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hf x hx
    · intro y hy
      refine ⟨Uᴴ *ᵥ y, hb y hy, ?_⟩
      change U *ᵥ (Uᴴ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
  · apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hb x hx
    · intro y hy
      refine ⟨U *ᵥ y, hf y hy, ?_⟩
      change Uᴴ *ᵥ (U *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]

/-! ## Rectangular inclusion algebra for the constructed basis -/

section RectangularAlgebra

variable {R T : Type*} [Fintype R] [DecidableEq R]
  [Fintype T] [DecidableEq T]

omit [DecidableEq C] [DecidableEq T] in
/-- The accepted square-matrix range argument, with a rectangular right side.
Only the column index changes; no additional analytic input is used. -/
theorem projection_left_fixes_rectangular
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (A : Matrix C T ℂ)
    (hA : LinearMap.range A.mulVecLin ≤ LinearMap.range J.mulVecLin) :
    (J * Jᴴ) * A = A := by
  let _ : DecidableEq T := Classical.decEq T
  ext c d
  have h := C126RecurrentFaithfulMixture.projection_fixes_range J hJ
    (A *ᵥ Pi.single d 1) (hA ⟨Pi.single d 1, rfl⟩)
  rw [Matrix.mulVec_mulVec] at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun h c

omit [DecidableEq C] in
theorem restriction_intertwines
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (U : Op C)
    (hInv : ∀ x : C → ℂ, x ∈ LinearMap.range J.mulVecLin →
      U *ᵥ x ∈ LinearMap.range J.mulVecLin) :
    U * J = J * (Jᴴ * U * J) := by
  have hA : LinearMap.range (U * J).mulVecLin ≤
      LinearMap.range J.mulVecLin := by
    rintro y ⟨x, rfl⟩
    change (U * J) *ᵥ x ∈ LinearMap.range J.mulVecLin
    have hx : J *ᵥ x ∈ LinearMap.range J.mulVecLin := ⟨x, rfl⟩
    simpa only [Matrix.mulVec_mulVec] using hInv (J *ᵥ x) hx
  have hfix := projection_left_fixes_rectangular J hJ (U * J) hA
  calc
    U * J = (J * Jᴴ) * (U * J) := hfix.symm
    _ = J * (Jᴴ * U * J) := by simp only [Matrix.mul_assoc]

omit [DecidableEq C] [Fintype R] [DecidableEq R] in
theorem compression_conjTranspose (J : Matrix C R ℂ) (U : Op C) :
    (Jᴴ * U * J)ᴴ = Jᴴ * Uᴴ * J := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem restriction_two_sided_unitary
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (U : Op C)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hf : U * J = J * (Jᴴ * U * J))
    (hb : Uᴴ * J = J * (Jᴴ * Uᴴ * J)) :
    (Jᴴ * U * J)ᴴ * (Jᴴ * U * J) = 1 ∧
    (Jᴴ * U * J) * (Jᴴ * U * J)ᴴ = 1 := by
  constructor
  · calc
      _ = (Jᴴ * Uᴴ * J) * (Jᴴ * U * J) := by
        rw [compression_conjTranspose]
      _ = Jᴴ * Uᴴ * (J * (Jᴴ * U * J)) := by
        simp only [Matrix.mul_assoc]
      _ = Jᴴ * Uᴴ * (U * J) := by rw [← hf]
      _ = (Jᴴ * (Uᴴ * U)) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hUL, Matrix.mul_one, hJ]
  · calc
      _ = (Jᴴ * U * J) * (Jᴴ * Uᴴ * J) := by
        rw [compression_conjTranspose]
      _ = Jᴴ * U * (J * (Jᴴ * Uᴴ * J)) := by
        simp only [Matrix.mul_assoc]
      _ = Jᴴ * U * (Uᴴ * J) := by rw [← hb]
      _ = (Jᴴ * (U * Uᴴ)) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hUR, Matrix.mul_one, hJ]

omit [DecidableEq C] in
theorem support_transport_of_intertwining
    (J : Matrix C R ℂ) (U : Op C) (u : Op R)
    (hf : U * J = J * u) (huR : u * uᴴ = 1) :
    U * (J * Jᴴ) * Uᴴ = J * Jᴴ := by
  calc
    _ = (U * J) * (U * J)ᴴ := by
      simp only [Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = (J * u) * (J * u)ᴴ := by rw [hf]
    _ = J * (u * uᴴ) * Jᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = J * Jᴴ := by rw [huR, Matrix.mul_one]

end RectangularAlgebra

theorem support_commutes_of_transport
    (U P : Op C) (hUL : Uᴴ * U = 1) (hP : U * P * Uᴴ = P) :
    U * P = P * U := by
  calc
    U * P = U * P * (Uᴴ * U) := by rw [hUL, Matrix.mul_one]
    _ = (U * P * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = P * U := by rw [hP]

/-! ## Concrete objects and a pointwise restriction packet -/

/-- The index of the chosen orthonormal basis of the channel's recurrent subspace. -/
abbrev RecurrentIndex (Phi : Op C →ₗ[ℂ] Op C) := BasisIndex (recurrent Phi)

/-- The recurrent inclusion matrix in the chosen orthonormal basis. -/
noncomputable def recurrentInclusion (Phi : Op C →ₗ[ℂ] Op C) :
    Matrix C (RecurrentIndex Phi) ℂ := basisInclusion (recurrent Phi)

/-- The compression of the given operator through the recurrent inclusion. -/
noncomputable def restrictedAction (Phi : Op C →ₗ[ℂ] Op C) (U : Op C) :
    Op (RecurrentIndex Phi) :=
  (recurrentInclusion Phi)ᴴ * U * recurrentInclusion Phi

/-- The orthogonal projection onto the recurrent subspace. -/
noncomputable def recurrentProjection (Phi : Op C →ₗ[ℂ] Op C) : Op C :=
  recurrentInclusion Phi * (recurrentInclusion Phi)ᴴ

/-- Every field concerns the actual recurrent definition and its constructed J.
This pointwise packet does not assert a Lie/group representation theorem. -/
structure RecurrentActionPacket (Phi : Op C →ₗ[ℂ] Op C) (U : Op C) : Prop where
  density_forward : ∀ rho : Op C, StationaryDensity Phi rho →
    StationaryDensity Phi (U * rho * Uᴴ)
  density_adjoint : ∀ rho : Op C, StationaryDensity Phi rho →
    StationaryDensity Phi (Uᴴ * rho * U)
  recurrent_map : (recurrent Phi).map U.mulVecLin = recurrent Phi
  recurrent_adjoint_map : (recurrent Phi).map (Uᴴ).mulVecLin = recurrent Phi
  inclusion_isometry : (recurrentInclusion Phi)ᴴ * recurrentInclusion Phi = 1
  inclusion_range : LinearMap.range (recurrentInclusion Phi).mulVecLin = recurrent Phi
  intertwining : U * recurrentInclusion Phi =
    recurrentInclusion Phi * restrictedAction Phi U
  adjoint_intertwining : Uᴴ * recurrentInclusion Phi =
    recurrentInclusion Phi * (restrictedAction Phi U)ᴴ
  restricted_left_unitary : (restrictedAction Phi U)ᴴ * restrictedAction Phi U = 1
  restricted_right_unitary : restrictedAction Phi U * (restrictedAction Phi U)ᴴ = 1
  projection_transport : U * recurrentProjection Phi * Uᴴ = recurrentProjection Phi
  projection_commutes : U * recurrentProjection Phi = recurrentProjection Phi * U

/-- Generic local assembly. Its sole covariance premise is about a linear map;
the next theorem discharges it at the actual physical catalyst output. -/
theorem covariant_recurrent_unitary_action
    (Phi : Op C →ₗ[ℂ] Op C) (U : Op C)
    (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (hcov : ∀ X : Op C, Phi (U * X * Uᴴ) = U * Phi X * Uᴴ) :
    RecurrentActionPacket Phi U := by
  classical
  obtain ⟨hf, hb⟩ := recurrent_forward_and_adjoint Phi U hUL hUR hcov
  obtain ⟨hmap, hmapadj⟩ :=
    recurrent_map_eq_and_adjoint_map_eq Phi U hUL hUR hcov
  let J := recurrentInclusion Phi
  have hJ : Jᴴ * J = 1 := basisInclusion_isometry (recurrent Phi)
  have hrange : LinearMap.range J.mulVecLin = recurrent Phi :=
    basisInclusion_range (recurrent Phi)
  have hfJ : U * J = J * (Jᴴ * U * J) := by
    apply restriction_intertwines J hJ U
    intro x hx
    rw [hrange] at hx ⊢
    exact hf x hx
  have hbJ : Uᴴ * J = J * (Jᴴ * Uᴴ * J) := by
    apply restriction_intertwines J hJ Uᴴ
    intro x hx
    rw [hrange] at hx ⊢
    exact hb x hx
  obtain ⟨huL, huR⟩ := restriction_two_sided_unitary J hJ U hUL hUR hfJ hbJ
  have hPadj : U * (J * Jᴴ) * Uᴴ = J * Jᴴ :=
    support_transport_of_intertwining J U (Jᴴ * U * J) hfJ huR
  refine
    { density_forward := stationaryDensity_conjugate Phi U hUL hcov
      density_adjoint := stationaryDensity_adjoint Phi U hUL hUR hcov
      recurrent_map := hmap
      recurrent_adjoint_map := hmapadj
      inclusion_isometry := hJ
      inclusion_range := hrange
      intertwining := hfJ
      adjoint_intertwining := ?_
      restricted_left_unitary := huL
      restricted_right_unitary := huR
      projection_transport := hPadj
      projection_commutes := support_commutes_of_transport U (J * Jᴴ) hUL hPadj }
  change Uᴴ * J = J * (Jᴴ * U * J)ᴴ
  rw [compression_conjTranspose]
  exact hbJ

/-! ## Actual physical instantiation and residual-source specialization -/

section Actual

variable {A B : Type*} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
/-- The actual map is displayed explicitly. No desired recurrent or support
invariance, no inverse covariance and no central-weight equality is a premise.
Physical PSD/trace-one source and V-isometry assumptions can be carried by the
caller; this transport proof only needs the displayed source stabilizer and
intertwiner equations plus ordinary full-space unitary equations. -/
theorem actual_recurrent_unitary_action
    (eta : Matrix A A ℂ) (V : Matrix (C × B) (C × A) ℂ)
    (UC : Op C) (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUCLeft : UCᴴ * UC = 1) (hUCRight : UC * UCᴴ = 1)
    (hUB : UBᴴ * UB = 1) (hsource : UA * eta * UAᴴ = eta)
    (hint : (UC ⊗ₖ UB) * V = V * (UC ⊗ₖ UA)) :
    RecurrentActionPacket
      (C126ResidualSourceCovariance.catalystOutputLinearMap eta V) UC := by
  apply covariant_recurrent_unitary_action
    (C126ResidualSourceCovariance.catalystOutputLinearMap eta V) UC
    hUCLeft hUCRight
  intro X
  exact C126ResidualSourceCovariance.actual_catalyst_covariance
    eta V UC UA UB hUB hsource hint X

omit [DecidableEq A] in
/-- Pointwise at any supplied residual-source symmetry. G need not have any
group structure for this conclusion; representation/continuity claims are
outside this packet. Both actual onto transports and the constructed unitary
are conclusions, including when individual fixed densities are singular. -/
theorem residual_actual_recurrent_unitary_action {G : Type*}
    (eta : Matrix A A ℂ) (V : Matrix (C × B) (C × A) ℂ)
    (UC : G → Op C) (UA : G → Matrix A A ℂ) (UB : G → Matrix B B ℂ)
    (g : G) (hg : C126ResidualSourceCovariance.sourceStabilizes UA eta g)
    (hUCLeft : (UC g)ᴴ * UC g = 1)
    (hUCRight : UC g * (UC g)ᴴ = 1)
    (hUB : (UB g)ᴴ * UB g = 1)
    (hint : (UC g ⊗ₖ UB g) * V = V * (UC g ⊗ₖ UA g)) :
    RecurrentActionPacket
      (C126ResidualSourceCovariance.catalystOutputLinearMap eta V) (UC g) := by
  exact actual_recurrent_unitary_action eta V (UC g) (UA g) (UB g)
    hUCLeft hUCRight hUB hg hint

end Actual

end C126ResidualActualRecurrentUnitaryAction

-- Ordinary rooted audits for every owned theorem.
