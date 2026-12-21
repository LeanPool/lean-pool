/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.AssociatedEquivariantDescent
public import LeanPool.AtiyahSinger.Topology.EquivariantBottRepresentation
public import LeanPool.AtiyahSinger.Topology.ExteriorFamilyContinuity
public import LeanPool.AtiyahSinger.Topology.OrthogonalFrameComplexification

/-!
# Exterior descent in the original orthogonal frames

Public module ID: M1978.

The original real orthogonal frame extends to a complex linear isometry for
the canonical Hermitian form on the actual tensor complexification. Its
exterior maps identify the original descended Bott parity bundles with the
pullback of the original exterior parity bundles of the complexification.
Every representative formula uses that same complex frame.

The proof uses the existing continuous exterior-family construction and the
actual associated quotient descent. This is the standard frame description
of associated exterior powers (HU IV.5; SG Appendix C), including rank zero.
It is used for the normal exterior Thom comparison. The control and boundary
comparison of compact-support classes is a separate subsequent step.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Elementwise

variable {n r : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V
    𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (EuclideanSpace ℝ (Fin r)) V]

local notation "R" => EuclideanSpace ℝ (Fin r)
local notation "W" => EuclideanSpace ℂ (Fin r)
local notation "GO" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))


attribute [local instance] orthogonalFrameTopology associatedVectorFiberAddCommGroup
  associatedVectorFiberModule associatedVectorTotalTopology exteriorAlgebraNormedAddCommGroup
  exteriorAlgebraNormedSpace exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology isFiniteRank_associatedEquivariant isFiniteRank_pullback

private theorem exterior_map_comp_apply_eq
    {U Midpoint H : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Midpoint] [Module ℂ Midpoint]
    [AddCommGroup H] [Module ℂ H]
    (f : U →ₗ[ℂ] Midpoint) (g : Midpoint →ₗ[ℂ] H) (h : U →ₗ[ℂ] H) (heq : ∀ x, g (f x) = h x)
    (u : ExteriorAlgebra ℂ U) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f u) = ExteriorAlgebra.map h u := by
  have hcomp : g.comp f = h := LinearMap.ext heq
  exact (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map f g) u).trans
    (congrArg (fun k : U →ₗ[ℂ] H ↦ ExteriorAlgebra.map k u) hcomp)

include n r V in
omit [IsManifold (𝓡 n) ∞ B] in
private theorem exists_orthogonalFrame_coordinates :
    letI := continuousSMul_orthogonalFrame r V I
    letI := complexificationTopology R V
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    ∃ L : ∀ p : P, W ≃ₗ[ℂ] C p.1,
      (∀ (p : P) (z : W), complexificationReIm (V p.1) (L p z) =
        (p.2 (WithLp.toLp 2 (fun i ↦ (z i).re)), p.2 (WithLp.toLp 2 (fun i ↦ (z i).im)))) ∧
      Continuous (fun z : P × W ↦ (⟨z.1.1, L z.1 z.2⟩ : TotalSpace Unit C)) ∧
      (∀ (p : P) (g : GO) (z : W),
        L (MulOpposite.op g • p) z = L p (orthogonalComplexificationRepresentation r g z)) ∧
      (∀ (p : P) (z w : W),
        (complexificationHermitianCore (V p.1)).inner (L p z) (L p w) = inner ℂ z w) := by
  classical
  let := continuousSMul_orthogonalFrame r V I
  let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
  let ρ := orthogonalComplexificationFiniteRepresentation r
  let := complexificationTopology R V
  let C := fun b : B ↦ ℂ ⊗[ℝ] V b
  obtain ⟨a, ha⟩ := exists_orthogonalFrame_complexification_iso (n := n) (r := r) (B := B) V
  let scalarAction : MulAction GO (Fin r → ℂ) := associatedRepresentationAction ρ.representation
  let := scalarAction
  let scalarContinuous : @ContinuousSMul GO (Fin r → ℂ) scalarAction.toSMul _ _ :=
    ⟨ρ.continuous_action⟩
  let := scalarContinuous
  let q := EuclideanSpace.equiv (Fin r) ℂ
  let L (p : P) : W ≃ₗ[ℂ] C p.1 := q.toLinearEquiv.trans
    ((associatedVectorFiberMkLinearEquiv hP ρ.representation p rfl).trans (a.linearEquiv p.1))
  have hL (p : P) (z : W) : complexificationReIm (V p.1) (L p z) =
      (p.2 (WithLp.toLp 2 (fun i ↦ (z i).re)),
        p.2 (WithLp.toLp 2 (fun i ↦ (z i).im))) := ha p (q z)
  have hLc : Continuous (fun z : P × W ↦ (⟨z.1.1, L z.1 z.2⟩ : TotalSpace Unit C)) := by
    have hc : Continuous (fun z : P × W ↦
        associatedBundleMk GO P (Fin r → ℂ) z.1 (q z.2)) :=
      continuous_quot_mk.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))
    exact a.continuous_total.comp
      ((associatedVectorTotalHomeomorph hP ρ.representation).symm.continuous.comp hc)
  have hcov (p : P) (g : GO) (z : W) :
      L (MulOpposite.op g • p) z = L p (orthogonalComplexificationRepresentation r g z) := by
    apply (complexificationReIm (V p.1)).injective
    have hleft := hL (MulOpposite.op g • p) z
    have hright := hL p (orthogonalComplexificationRepresentation r g z)
    refine Eq.trans hleft (Eq.trans ?_ hright.symm)
    apply Prod.ext
    · apply congrArg p.2
      ext i
      change ∑ j, (g.val i j) * (z j).re =
        (∑ j, (g.val i j : ℂ) * z j).re
      simp
    · apply congrArg p.2
      ext i
      change ∑ j, (g.val i j) * (z j).im =
        (∑ j, (g.val i j : ℂ) * z j).im
      simp
  have hmetric (p : P) (z w : W) :
      (complexificationHermitianCore (V p.1)).inner (L p z) (L p w) = inner ℂ z w := by
    change ((inner ℝ (complexificationReIm (V p.1) (L p z)).1
          (complexificationReIm (V p.1) (L p w)).1 +
        inner ℝ (complexificationReIm (V p.1) (L p z)).2
          (complexificationReIm (V p.1) (L p w)).2 : ℝ) : ℂ) +
      ((inner ℝ (complexificationReIm (V p.1) (L p z)).1
          (complexificationReIm (V p.1) (L p w)).2 -
        inner ℝ (complexificationReIm (V p.1) (L p z)).2
          (complexificationReIm (V p.1) (L p w)).1 : ℝ) : ℂ) * Complex.I = _
    rw [hL, hL]
    simp only [p.2.inner_map_map, PiLp.inner_apply, RCLike.inner_apply']
    change (((∑ i, (z i).re * (w i).re) + ∑ i, (z i).im * (w i).im : ℝ) : ℂ) +
      (((∑ i, (z i).re * (w i).im) - ∑ i, (z i).im * (w i).re : ℝ) : ℂ) * Complex.I =
        ∑ i, star (z i) * w i
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
      Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Complex.ext <;> simp [sub_eq_add_neg]
  exact ⟨L, hL, hLc, hcov, hmetric⟩

private theorem continuous_associated_frame_map
    {G Q X B U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Q] [TopologicalSpace X] [TopologicalSpace B]
    [MulAction Gᵐᵒᵖ Q] [ContinuousSMul Gᵐᵒᵖ Q]
    [MulAction G X]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {H : B → Type*} [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [TopologicalSpace (TotalSpace Unit H)]
    {projection : Q → B} (hP : IsPrincipalBundle G projection)
    (d : letI := modelTopology U (Trivial Q U)
      Iso (Trivial Q U) (projection *ᵖ H)) :
    let base : C(AssociatedBundle G Q X, B) := associatedBundleProjection hP
    let := modelTopology U (Trivial Q U)
    let := modelTopology U (Trivial X U)
    Continuous (fun z : Q × TotalSpace Unit (Trivial X U) ↦
      (⟨associatedBundleMk G Q X z.1 z.2.proj, d.linearEquiv z.1 z.2.snd⟩ :
        TotalSpace Unit ((base : AssociatedBundle G Q X → B) *ᵖ H))) := by
  intro base _ _
  let pr : C(Q, B) := ⟨projection, hP.projection_properties.1⟩
  let eX := (unitTotalHomeomorph U (Trivial X U)).trans (Trivial.homeomorphProd X U)
  let eQ := (unitTotalHomeomorph U (Trivial Q U)).trans (Trivial.homeomorphProd Q U)
  have hb : Continuous (fun z : Q × TotalSpace Unit (Trivial X U) ↦
      associatedBundleMk G Q X z.1 z.2.proj) :=
    continuous_quot_mk.comp (continuous_fst.prodMk (eX.continuous.fst.comp continuous_snd))
  have hv := eQ.symm.continuous.comp
    (continuous_fst.prodMk (eX.continuous.snd.comp continuous_snd))
  apply (inducing_pullbackTotalSpaceEmbedding Unit H base).continuous_iff.mpr
  exact hb.prodMk ((Pullback.continuous_lift Unit H pr).comp (d.continuous_total.comp hv))

private theorem exists_associated_frame_iso
    {G Q X B U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Q] [TopologicalSpace X] [TopologicalSpace B]
    [MulAction Gᵐᵒᵖ Q] [ContinuousSMul Gᵐᵒᵖ Q]
    [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {H : B → Type*} [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [TopologicalSpace (TotalSpace Unit H)] [IsFiniteRank H]
    {projection : Q → B} (hP : IsPrincipalBundle G projection)
    (σ : letI := modelTopology U (Trivial X U)
      EquivariantStructure G (Trivial X U))
    (d : letI := modelTopology U (Trivial Q U)
      Iso (Trivial Q U) (projection *ᵖ H))
    (hcov : letI := modelTopology U (Trivial X U)
      letI := modelTopology U (Trivial Q U)
      ∀ (p : Q) (g : G) (x : X) (v : U),
        HEq (d.linearEquiv (MulOpposite.op g • p) (σ.linearMap g⁻¹ x v)) (d.linearEquiv p v)) :
    let base : C(AssociatedBundle G Q X, B) := associatedBundleProjection hP
    letI := modelTopology U (Trivial X U)
    letI := modelTopology U (Trivial Q U)
    letI := isFiniteRank_model U (Trivial X U)
    ∃ a : Iso (AssociatedEquivariantFiber hP σ) ((base : AssociatedBundle G Q X → B) *ᵖ H),
      ∀ (p : Q) (x : X) (v : U),
        a.linearEquiv (associatedBundleMk G Q X p x)
          (associatedEquivariantFiberMk hP σ p x rfl v) = d.linearEquiv p v := by
  let := modelTopology U (Trivial Q U)
  let := modelTopology U (Trivial X U)
  let := isFiniteRank_model U (Trivial X U)
  intro base
  let J (p : Q) (x : X) : U ≃ₗ[ℂ] ((base : AssociatedBundle G Q X → B) *ᵖ H)
      (associatedBundleMk G Q X p x) := d.linearEquiv p
  apply exists_associatedEquivariant_iso_of_covariant_equiv hP σ _ J
    (continuous_associated_frame_map (X := X) hP d)
  intro p g w
  apply TotalSpace.ext
  · exact (associatedBundleMk_smul p g (g⁻¹ • w.proj)).trans
      (congrArg (associatedBundleMk G Q X p) (smul_inv_smul g w.proj))
  · exact hcov p g w.proj w.snd

include n r V in
omit [IsManifold (𝓡 n) ∞ B] in
private theorem exists_orthogonalFrame_exterior_descent_of_coordinates (i : ZMod 2) :
    let := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    let := complexificationTopology R V
    let := orthogonalComplexificationDistribMulAction r
    let := orthogonalComplexification_continuousSMul r
    let Z := AssociatedBundle GO P W
    let base : C(Z, B) := associatedBundleProjection hP
    let Parity (i : ZMod 2) : Type := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i
    let (i : ZMod 2) := modelTopology (Parity i) (Trivial W (Parity i))
    let (i : ZMod 2) := isFiniteRank_model (Parity i) (Trivial W (Parity i))
    let σ (i : ZMod 2) := exteriorParityEquivariantStructure (G := GO) (V := W) i
    ∀ (L : ∀ p : P, W ≃ₗ[ℂ] C p.1),
      Continuous (fun z : P × W ↦ (⟨z.1.1, L z.1 z.2⟩ : TotalSpace Unit C)) →
      (∀ (p : P) (g : GO) z,
        L (MulOpposite.op g • p) z = L p (orthogonalComplexificationRepresentation r g z)) →
        ∃ u : Iso (AssociatedEquivariantFiber hP (σ i))
            ((base : Z → B) *ᵖ (fun b ↦
              CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i)),
          ∀ (p : P) (z : W) (w : Parity i),
            (u.linearEquiv (associatedBundleMk GO P W p z)
              (associatedEquivariantFiberMk hP (σ i) p z rfl w)).val =
                ExteriorAlgebra.map (L p).toLinearMap w.val := by
  classical
  intro _ hP C _ _ _ Z base Parity _ _ σ L hLc hcov
  let := ComplexBundle.isFiniteRank_complexification R V
  let pr : C(P, B) := ⟨orthogonalFrameProjection r V, hP.projection_properties.1⟩
  have fam := exists_exteriorParity_family_iso (E := C) (V := W)
    pr (fun p ↦ (L p).toLinearMap) (fun p ↦ (L p).bijective) hLc i
  let := modelTopology (Parity i) (Trivial P (Parity i))
  let d := fam.choose
  have hd (p : P) (w : Parity i) :
      (d.linearEquiv p w).val = ExteriorAlgebra.map (L p).toLinearMap w.val :=
    fam.choose_spec p w
  clear_value d
  let : FiniteDimensional ℂ (Parity i) := Module.Finite.of_injective
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i).subtype Subtype.val_injective
  have hdescent := exists_associated_frame_iso hP (σ i) d (by
    intro p g z w
    apply heq_of_eq
    apply Subtype.ext
    change (d.linearEquiv (MulOpposite.op g • p)
      (exteriorParityAction g⁻¹ i w)).val = (d.linearEquiv p w).val
    have h₁ := hd (MulOpposite.op g • p) (exteriorParityAction g⁻¹ i w)
    have h₂ := exterior_map_comp_apply_eq (DistribSMul.toLinearMap ℂ W g⁻¹)
      (L (MulOpposite.op g • p)).toLinearMap (L p).toLinearMap
      (fun v ↦ (hcov p g (g⁻¹ • v)).trans (congrArg (L p) (smul_inv_smul g v))) w.val
    exact h₁.trans (h₂.trans (hd p w).symm))
  let u := hdescent.choose
  have hu := hdescent.choose_spec
  exact ⟨u, fun p z w ↦ (congrArg Subtype.val (hu p z w)).trans (hd p w)⟩

include n r V in
omit [IsManifold (𝓡 n) ∞ B] in
-- Keep the original scalar-extension fibers and both descended parity topologies together.
/-- Orthogonal frame coordinates descend on the original exterior parity bundles. -/
theorem exists_orthogonalFrame_exterior_descent :
    let := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    let := complexificationTopology R V
    let := orthogonalComplexificationDistribMulAction r
    let := orthogonalComplexification_continuousSMul r
    let Z := AssociatedBundle GO P W
    let base : C(Z, B) := associatedBundleProjection hP
    let Parity (i : ZMod 2) : Type := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i
    let (i : ZMod 2) := modelTopology (Parity i) (Trivial W (Parity i))
    let (i : ZMod 2) := isFiniteRank_model (Parity i) (Trivial W (Parity i))
    let σ (i : ZMod 2) := exteriorParityEquivariantStructure (G := GO) (V := W) i
    ∃ L : ∀ p : P, W ≃ₗ[ℂ] C p.1,
      (∀ (p : P) (z : W), complexificationReIm (V p.1) (L p z) =
        (p.2 (WithLp.toLp 2 (fun j ↦ (z j).re)),
          p.2 (WithLp.toLp 2 (fun j ↦ (z j).im)))) ∧
      (∀ (p : P) (z w : W),
        (complexificationHermitianCore (V p.1)).inner (L p z) (L p w) = inner ℂ z w) ∧
      ∀ i : ZMod 2,
        ∃ u : Iso (AssociatedEquivariantFiber hP (σ i))
            ((base : Z → B) *ᵖ (fun b ↦
              CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i)),
          ∀ (p : P) (z : W) (w : Parity i),
            (u.linearEquiv (associatedBundleMk GO P W p z)
              (associatedEquivariantFiberMk hP (σ i) p z rfl w)).val =
                ExteriorAlgebra.map (L p).toLinearMap w.val := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨L, hL, hLc, hcov, hmetric⟩ :=
    exists_orthogonalFrame_coordinates (n := n) (r := r) (B := B) V
  exact ⟨L, hL, hmetric,
    fun i ↦ exists_orthogonalFrame_exterior_descent_of_coordinates (n := n) (r := r) V i L hLc hcov⟩

end AtiyahSinger
