/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtensionSelector
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.LiminfDirectionRepresentative
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of marked events

Each marked event is a countable union of measurable events indexed by finite geodesic prefixes.
A measurable face representative removes the uncountable choice of a directing face in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem measurable_directionTilt (g : DifferentiableShape) :
    Measurable (directionTilt g) := by
  have hPoint : Measurable (fun ξ : Direction => quadrantInclusion ξ.val) := by
    unfold quadrantInclusion
    fun_prop
  exact (((measurable_fderiv_apply_const ℝ (quadrantExtension g.val) (1, 0)).comp
    hPoint).neg).prodMk
      (((measurable_fderiv_apply_const ℝ (quadrantExtension g.val) (0, 1)).comp
        hPoint).neg)

/--
The countable sign event `Ω₁'` is the process event intersected with its fixed-direction sign
events, separate from Birkhoff convergence (`eq:erg`, `eq:mark-stat`).
-/
theorem signEqualityEvent_eq_inter
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction) :
    signEqualityEvent P D = P.event ∩
      ⋂ ξ : {ξ : Direction // ξ ∈ D}, fixedDirectionSignEvent P ξ := by
  classical
  -- Separate membership in the process event from agreement at the countable directions.
  ext ω
  simp only [signEqualityEvent, fixedDirectionSignEvent, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hω, hSigns⟩
    refine ⟨hω, ?_⟩
    intro ξ
    exact ⟨hω, hSigns ξ.val ξ.property⟩
  · rintro ⟨hω, hSigns⟩
    refine ⟨hω, ?_⟩
    intro ξ hξ
    exact (hSigns ⟨ξ, hξ⟩).2

/--
The countable sign event is measurable when its direction set is countable (`eq:erg`,
`eq:mark-stat`).
-/
theorem measurable_sign_equality_event
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) :
    MeasurableSet (signEqualityEvent P D) := by
  have : Countable {ξ : Direction // ξ ∈ D} := hDcount.to_subtype
  rw [signEqualityEvent_eq_inter]
  exact P.measurable_event.inter (MeasurableSet.iInter fun ξ =>
    (Proof.fixed_direction_sign_agreement P ξ).1)

/-- The countable sign event is invariant under lattice translations (`eq:erg`, `eq:mark-stat`). -/
theorem sign_equality_event_shift_iff
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (z : Lattice) (ω : WeightEnvironment) :
    shiftEnvironment z ω ∈ signEqualityEvent P D ↔
      ω ∈ signEqualityEvent P D := by
  classical
  -- Translation invariance follows separately for the process and each direction.
  rw [signEqualityEvent_eq_inter]
  simp only [Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨hShift, hSigns⟩
    refine ⟨(P.invariant_event z ω).mp hShift, ?_⟩
    intro ξ
    exact ((Proof.fixed_direction_sign_agreement P ξ.val).2.2.1 z ω).mp
      (hSigns ξ)
  · rintro ⟨hEvent, hSigns⟩
    refine ⟨(P.invariant_event z ω).mpr hEvent, ?_⟩
    intro ξ
    exact ((Proof.fixed_direction_sign_agreement P ξ.val).2.2.1 z ω).mpr
      (hSigns ξ)

private theorem measurable_nontrivial_ray
    {α : Type*} [MeasurableSpace α] (π : α → (ℕ → Lattice))
    (hπ : Measurable π) : MeasurableSet {a | IsNontrivialRay (π a)} := by
  have hStep (e : Lattice) :
      MeasurableSet {a | ∃ n : ℕ, π a (n + 1) = π a n + e} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
      ((measurable_pi_apply (n + 1)).comp hπ)
      (((measurable_pi_apply n).comp hπ).add_const e)
  exact (hStep e₁).inter (hStep e₂)

private theorem liminf_representative_mem_face
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : DifferentiableShape} {hμ : NotAPointMass μ}
    {hmoment : HasAbsoluteMomentAbove μ 2}
    (hShape : IsShapeFunction μ g.val)
    {ω : WeightEnvironment} {u : Lattice} {π : ℕ → Lattice}
    (hπ : π ∈ 𝒢[ω,u]) {ξ ζ : Direction}
    (hdir : IsFaceDirected g ξ π)
    (hCoordinate : (ζ.val.1 : ℝ) = liminfEastCoordinate π) : ζ ∈ 𝒰[g, ξ] := by
  obtain ⟨_left, _right, η, _hCompact, _hLower, _hUpper, hη, hFace⟩ :=
    liminfEastCoordinate_mem_face_of_directed μ hμ hmoment g hShape
      ω u π hπ ξ hdir
  have hEq : ζ = η :=
    interiorDirection_eq_of_first_coordinate (hCoordinate.trans hη.symm)
  exact hEq.symm ▸ hFace

private theorem measurable_prefixMarkedEvent
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (Q : GeodesicBusemannProcess μ g hμ hmoment) (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hDcount : D.Countable)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (z : Lattice)
    {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) :
    MeasurableSet
      (prefixMarkedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z σ) := by
  classical
  let P := Q.toDirectionIndexedBusemannProcess
  let E := ExtendableEnvironment σ
  let π : E → (ℕ → Lattice) := eastFirstExtension σ
  have hπ : Measurable π := (Proof.eastFirstExtension_spec σ).2.1
  -- Restrict the selector to its measurable extendability, sign and nontriviality domain.
  let S : Set E := {a | a.val ∈ signEqualityEvent P D ∧ IsNontrivialRay (π a)}
  have hS : MeasurableSet S :=
    ((measurable_sign_equality_event P D hDcount).preimage measurable_subtypeVal).inter
      (measurable_nontrivial_ray π hπ)
  let env : S → WeightEnvironment := fun a => a.val.val
  let ray : S → (ℕ → Lattice) := fun a => π a.val
  have hEnv : Measurable env := measurable_subtypeVal.comp measurable_subtypeVal
  have hRay : Measurable ray := hπ.comp measurable_subtypeVal
  let s : S → ℝ := fun a => liminfEastCoordinate (ray a)
  have hs : Measurable s := Proof.measurable_liminfEastCoordinate ray hRay
  have hGeodesic (a : S) : ray a ∈ 𝒢[env a,u] :=
    ((Proof.eastFirstExtension_spec σ).2.2.1 a.val).1
  have hEvent (a : S) : env a ∈ Q.event := a.property.1.1
  -- The liminf direction lies in an interior face, so its first coordinate is strictly between zero
  -- and one.
  have hInterior (a : S) : 0 < s a ∧ s a < 1 := by
    obtain ⟨ξ, hdir⟩ := Q.nontrivial_directed (env a) (hEvent a)
      u (ray a) (hGeodesic a) a.property.2
    obtain ⟨_left, _right, η, _hCompact, _hLower, _hUpper, hCoordinate, _hFace⟩ :=
      liminfEastCoordinate_mem_face_of_directed μ hμ hmoment g hShape
        (env a) u (ray a) (hGeodesic a) ξ hdir
    have hFirst : 0 < (η.val.1 : ℝ) := by exact_mod_cast η.property.1
    have hSecond : 0 < (η.val.2 : ℝ) := by exact_mod_cast η.property.2.1
    change (η.val.1 : ℝ) = s a at hCoordinate
    constructor <;> linarith only [hCoordinate, hFirst, hSecond, η.property.2.2]
  let representative : S → Direction := fun a =>
    ⟨(Real.toNNReal (s a), Real.toNNReal (1 - s a)),
      ⟨Real.toNNReal_pos.mpr (hInterior a).1,
        Real.toNNReal_pos.mpr (sub_pos.mpr (hInterior a).2), by
          rw [Real.coe_toNNReal _ (hInterior a).1.le,
            Real.coe_toNNReal _ (sub_nonneg.mpr (hInterior a).2.le)]
          ring⟩⟩
  have hRepresentative : Measurable representative :=
    ((measurable_real_toNNReal.comp hs).prodMk
      (measurable_real_toNNReal.comp (measurable_const.sub hs))).subtype_mk
  have hCoordinate (a : S) :
      ((representative a).val.1 : ℝ) = liminfEastCoordinate (ray a) :=
    Real.coe_toNNReal _ (hInterior a).1.le
  have hBranchInputs (x y : Lattice) : Measurable
      (fun a : S =>
        ((representative a, env a, x, y) :
          Direction × WeightEnvironment × Lattice × Lattice)) := by
    fun_prop
  -- Joint branch evaluation and the defaulted passage limits give the measurable Jacobian.
  have hMinus (x y : Lattice) :
      Measurable (fun a => P.minus (representative a) (env a) x y) := by
    simpa [branchField, busemannMinus] using
      (measurable_branchField_comp P false (fun a : S =>
        ((representative a, env a, x, y) :
          Direction × WeightEnvironment × Lattice × Lattice)) (hBranchInputs x y))
  have hPlus (x y : Lattice) :
      Measurable (fun a => P.plus (representative a) (env a) x y) := by
    simpa [branchField, busemannPlus] using
      (measurable_branchField_comp P true (fun a : S =>
        ((representative a, env a, x, y) :
          Direction × WeightEnvironment × Lattice × Lattice)) (hBranchInputs x y))
  have hA (x y : Lattice) := Proof.measurable_geodesicBusemannVersion env ray hEnv hRay x y
  have hJ : Measurable (fun a =>
      J[P.minus (representative a) (env a), geodesicBusemannVersion (env a) (ray a),
        P.plus (representative a) (env a)] z) :=
    ((hMinus (z - e₁) z).sub (hA (z - e₁) z)).mul
      ((hPlus (z - e₂) z).sub (hA (z - e₂) z))
  have hTilt := (measurable_directionTilt g).comp hRepresentative
  let W : Set S := {a |
    TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g (representative a)) ∧
    TiltStrictlyBefore (directionTilt g (representative a)) (directionTilt g ζ₂) ∧
    (δ : ℝ) < J[P.minus (representative a) (env a),
      geodesicBusemannVersion (env a) (ray a), P.plus (representative a) (env a)] z}
  have hBefore (f k : S → ℝ × ℝ)
      (hf : Measurable f) (hk : Measurable k) :
      MeasurableSet {a | TiltStrictlyBefore (f a) (k a)} :=
    (measurableSet_le hf.fst hk.fst).inter
      ((measurableSet_le hk.snd hf.snd).inter (measurableSet_eq_fun hf hk).compl)
  have hW : MeasurableSet W :=
    (hBefore _ _ measurable_const hTilt).inter
      ((hBefore _ _ hTilt measurable_const).inter (measurableSet_lt measurable_const hJ))
  -- Face constancy replaces every possible witness direction by this one representative.
  have hWitness (a : S) :
      (∃ ξ : Direction, IsFaceDirected g ξ (ray a) ∧
        TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ξ) ∧
        TiltStrictlyBefore (directionTilt g ξ) (directionTilt g ζ₂) ∧
        (δ : ℝ) < J[P.minus ξ (env a), geodesicBusemannVersion (env a) (ray a),
          P.plus ξ (env a)] z) ↔ a ∈ W := by
    have hFace (ξ : Direction) (hdir : IsFaceDirected g ξ (ray a)) :
        representative a ∈ 𝒰[g, ξ] :=
      liminf_representative_mem_face (hμ := hμ) (hmoment := hmoment)
        hShape (hGeodesic a) hdir (hCoordinate a)
    constructor
    · rintro ⟨ξ, hdir, hLeft, hRight, hJacobian⟩
      have hGradient := hFace ξ hdir
      change shapeGradient g (representative a) = shapeGradient g ξ at hGradient
      have hTiltEq : directionTilt g (representative a) = directionTilt g ξ :=
        (directionTilt_eq_iff_shapeGradient_eq g (representative a) ξ).mpr hGradient
      have hBranches := Q.constant_on_face (env a) (hEvent a) ξ (representative a)
        (hFace ξ hdir)
      change _ ∧ _ ∧ _
      rw [hTiltEq, ← hBranches.1, ← hBranches.2]
      exact ⟨hLeft, hRight, hJacobian⟩
    · intro ha
      obtain ⟨ξ, hdir⟩ := Q.nontrivial_directed (env a) (hEvent a)
        u (ray a) (hGeodesic a) a.property.2
      have hGradient := hFace ξ hdir
      change shapeGradient g (representative a) = shapeGradient g ξ at hGradient
      have hFaces : 𝒰[g, representative a] = 𝒰[g, ξ] := by
        simp only [gFace, hGradient]
      have hDirected : IsFaceDirected g (representative a) (ray a) := by
        change GeodesicGeometry.IsDirectedInto (ray a)
          (Subtype.val '' 𝒰[g, representative a])
        rw [hFaces]
        exact hdir
      exact ⟨representative a, hDirected, ha⟩
  -- Measurable subtype inclusions return the witness set to the full environment space.
  have hEmbedding : MeasurableEmbedding env :=
    (MeasurableEmbedding.subtypeVal (Proof.eastFirstExtension_spec σ).1).comp
      (MeasurableEmbedding.subtypeVal hS)
  have hImage : prefixMarkedEvent P D ζ₁ ζ₂ δ z σ = env '' W := by
    ext ω
    constructor
    · rintro ⟨hExtendable, hSign, hNontrivial, hWitnessDirection⟩
      let a : S := ⟨⟨ω, hExtendable⟩, hSign, hNontrivial⟩
      exact ⟨a, (hWitness a).mp hWitnessDirection, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.val.property, a.property.1, a.property.2, (hWitness a).mpr ha⟩
  rw [hImage]
  exact hEmbedding.measurableSet_image.mpr hW

/--
Each finite-prefix marked witness event is measurable, and their countable union is the marked
event (Proposition 6.3, `eq:mark`).
-/
theorem Proof.measurable_marked_events
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hDcount : D.Countable)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (z : Lattice) :
    (∀ (u : Lattice) (d : ℕ × ℕ) (σ : Path u d),
      MeasurableSet
        (prefixMarkedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z σ)) ∧
    (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z =
      ⋃ (u : Lattice) (d : ℕ × ℕ) (σ : Path u d),
        prefixMarkedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z σ) ∧
    MeasurableSet
      (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z) := by
  classical
  -- Each finite prefix has a measurable marked event, with nontriviality included.
  have hPrefix (u : Lattice) (d : ℕ × ℕ) (σ : Path u d) :=
    measurable_prefixMarkedEvent Q hShape D hDcount ζ₁ ζ₂ δ z σ
  -- Finite paths give a countable index set for the selected family.
  have hUnion : markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z =
      ⋃ (u : Lattice) (d : ℕ × ℕ) (σ : Path u d),
        prefixMarkedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z σ := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hSign, π, ⟨u, d, σ, hExtendable, rfl⟩, hNontrivial, hWitness⟩
      exact ⟨u, d, σ, hExtendable, hSign, hNontrivial, hWitness⟩
    · rintro ⟨u, d, σ, hExtendable, hSign, hNontrivial, hWitness⟩
      exact ⟨hSign, eastFirstExtension σ ⟨ω, hExtendable⟩,
        ⟨u, d, σ, hExtendable, rfl⟩, hNontrivial, hWitness⟩
  refine ⟨hPrefix, hUnion, ?_⟩
  rw [hUnion]
  exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun d =>
    MeasurableSet.iUnion fun σ => hPrefix u d σ

end LPP.NoThreeGeodesics
