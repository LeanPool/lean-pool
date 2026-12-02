/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ContinuousHermitianMetric
public import LeanPool.AtiyahSinger.Topology.SupportedBundleThom

/-!
# The supported Thom operator with explicit Hermitian metric data

Public module ID: M1906.

The input is the original complex bundle and a continuous Hermitian metric as
explicit form data. Inside the adapter only, the form supplies the norm needed
by the existing exterior-symbol API. The base, fibers, additive and complex
module structures, original total-space topology and its compact-support K group
are retained. No global metric or norm instance is installed, and no canonical
metric is selected from the existence theorem.

The map is exactly the supported tensor operator from `SupportedBundleThom`.
Its independence from the metric follows by the convex family on the same
original bundle. A fixed input triple uses one common cutoff and the same
compact zero-section control throughout this family. This applies to a given
metric on any locally compact Hausdorff base; paracompactness is needed only
when separately invoking metric existence.

Sources: Karoubi I.8.7 for the convex metric homotopy, IV.1.10--1.11 for the
supported Thom operator, and Spin Geometry C.13. Independence of this specified
operator is the corresponding project argument using those constructions and
the existing uniform compact-control homotopy invariance. The original installed-metric
comparison is proved by equality of the actual tensor triples. Metric independence is proved
by the common-control convex symbol homotopy.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle

open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

section ExplicitMetric

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]

/-- The original supported tensor operator, evaluated using this explicit Hermitian form. -/
def supportedThomHom (h : ContinuousHermitianMetric E) :
    CompactSupportKZero X →+ CompactSupportKZero (TotalSpace Unit E) :=
  letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
  letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (h.toCore x).toCore
  AtiyahSinger.ComplexBundle.supportedThomHom E h.continuous_pairing

omit [LocallyCompactSpace X] [T2Space X] [IsFiniteRank E] in
private theorem cliffordSymbol_metric_affine
    (h₀ h₁ : ContinuousHermitianMetric E) (t : I) (x : X) (v : E x) :
    let C (h : ContinuousHermitianMetric E) : Module.End ℂ (ExteriorAlgebra ℂ (E x)) :=
      letI := (h.toCore x).toNormedAddCommGroup
      letI := InnerProductSpace.ofCore (h.toCore x).toCore
      cliffordSymbol v
    C (h₀.convexCombination h₁ t) =
      (((1 - (t : ℝ) : ℝ) : ℂ)) • C h₀ + ((t : ℝ) : ℂ) • C h₁ := by
  let N (h : ContinuousHermitianMetric E) := (h.toCore x).toNormedAddCommGroup
  let P (h : ContinuousHermitianMetric E) := InnerProductSpace.ofCore (h.toCore x).toCore
  let R (h : ContinuousHermitianMetric E) : E x →ₗ[ℂ] ℂ :=
    letI := N h
    letI := P h
    innerₛₗ ℂ v
  have hR : R (h₀.convexCombination h₁ t) =
      (((1 - (t : ℝ) : ℝ) : ℂ)) • R h₀ + ((t : ℝ) : ℂ) • R h₁ := by
    apply LinearMap.ext
    intro w
    rfl
  let W := Algebra.lmul ℂ (ExteriorAlgebra ℂ (E x)) (ExteriorAlgebra.ι ℂ v)
  change W - CliffordAlgebra.contractLeft (R (h₀.convexCombination h₁ t)) =
    (((1 - (t : ℝ) : ℝ) : ℂ)) •
        (W - CliffordAlgebra.contractLeft (R h₀)) +
      ((t : ℝ) : ℂ) • (W - CliffordAlgebra.contractLeft (R h₁))
  rw [hR, map_add, map_smul, map_smul]
  have ht : (((1 - (t : ℝ) : ℝ) : ℂ)) + ((t : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, ht, one_smul]

omit [LocallyCompactSpace X] [T2Space X] [IsFiniteRank E] in
private theorem thomTensorSymbol_metric_affine {F G : Type _} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] (d : F →ₗ[ℂ] G) (d' : G →ₗ[ℂ] F)
    (h₀ h₁ : ContinuousHermitianMetric E) (t : I) (x : X) (v : E x) :
    let T (h : ContinuousHermitianMetric E) :=
      letI := (h.toCore x).toNormedAddCommGroup
      letI := InnerProductSpace.ofCore (h.toCore x).toCore
      thomTensorSymbol d d' v
    T (h₀.convexCombination h₁ t) =
      (((1 - (t : ℝ) : ℝ) : ℂ)) • T h₀ + ((t : ℝ) : ℂ) • T h₁ := by
  let C (h : ContinuousHermitianMetric E) (i : ZMod 2) :=
    letI := (h.toCore x).toNormedAddCommGroup
    letI := InnerProductSpace.ofCore (h.toCore x).toCore
    cliffordSymbolParity v i
  have hC (i : ZMod 2) : C (h₀.convexCombination h₁ t) i =
      (((1 - (t : ℝ) : ℝ) : ℂ)) • C h₀ i + ((t : ℝ) : ℂ) • C h₁ i := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact LinearMap.congr_fun (cliffordSymbol_metric_affine h₀ h₁ t x v) w.val
  have ht : (((1 - (t : ℝ) : ℝ) : ℂ)) + ((t : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  let P (i : ZMod 2) : Type _ := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
  let T (c₀ : P 0 →ₗ[ℂ] P 1) (c₁ : P 1 →ₗ[ℂ] P 0) :=
    ((TensorProduct.map d (LinearMap.id : P 0 →ₗ[ℂ] P 0)).coprod
      (-(TensorProduct.map (LinearMap.id : G →ₗ[ℂ] G) c₁))).prod
        ((TensorProduct.map (LinearMap.id : F →ₗ[ℂ] F) c₀).coprod
          (-(TensorProduct.map d' (LinearMap.id : P 1 →ₗ[ℂ] P 1))))
  have hT (c₀ e₀ : P 0 →ₗ[ℂ] P 1) (c₁ e₁ : P 1 →ₗ[ℂ] P 0)
      (r s : ℂ) (hrs : r + s = 1) :
      T (r • c₀ + s • e₀) (r • c₁ + s • e₁) =
        r • T c₀ c₁ + s • T e₀ e₁ := by
    as_aux_lemma =>
      apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
        intro a b <;> apply Prod.ext <;>
        simp only [T, LinearMap.coe_comp, LinearMap.coe_inl,
          LinearMap.coe_inr, Function.comp_apply, LinearMap.prod_apply, Function.prod_apply,
          LinearMap.coprod_apply, TensorProduct.map_tmul, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_coe, id_eq, TensorProduct.tmul_add,
          LinearMap.neg_apply, map_zero, add_zero, zero_add, LinearMap.coe_add,
          LinearMap.coe_smul, Pi.add_apply, Pi.smul_apply, Prod.smul_mk,
          TensorProduct.tmul_smul, Prod.mk_add_mk, neg_add_rev, smul_neg]
      · rw [← add_smul, hrs, one_smul]
      · exact add_comm _ _
      · rw [← neg_add, ← add_smul, hrs, one_smul]
  change T (C (h₀.convexCombination h₁ t) 0) (C (h₀.convexCombination h₁ t) 1) =
    (((1 - (t : ℝ) : ℝ) : ℂ)) • T (C h₀ 0) (C h₀ 1) +
      ((t : ℝ) : ℂ) • T (C h₁ 0) (C h₁ 1)
  rw [hC 0, hC 1]
  exact hT (C h₀ 0) (C h₁ 0) (C h₀ 1) (C h₁ 1) _ _ ht

-- Isolate the common-control homotopy after retaining both original endpoint formulas.
/-- The specified supported Thom homomorphism is independent of the continuous Hermitian metric. -/
theorem supportedThomHom_eq (h₀ h₁ : ContinuousHermitianMetric E) :
    h₀.supportedThomHom = h₁.supportedThomHom := by
  /- Keep the original support triple and one cutoff fixed. Linearity of contraction in
  the Hermitian form makes the forward tensor symbol affine in the metric. Its convex
  family is invertible off the same compact zero control; finite-rank inverse continuity
  then supplies a genuine bundle-isomorphism homotopy, with the original endpoints. -/
  classical
  -- Fix one original input representative and one common cutoff for both metrics.
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := supportBundleTriple_compactSupportClass_surjective x
  obtain ⟨U, hU, hcontrol, L, hL, _hUL, ρ, hzero, hone⟩ :=
    exists_time_cutoff a.datum.control a.datum.isCompact_control
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  let Source : X → Type _ := fun x ↦
    (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let Target : X → Type _ := fun x ↦
    (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let : IsFiniteRank (p *ᵖ Source) := isFiniteRank_pullback (E := Source) p
  let : IsFiniteRank (p *ᵖ Target) := isFiniteRank_pullback (E := Target) p
  let A (h : ContinuousHermitianMetric E) :
      CompactSupportTriple (p *ᵖ Source) (p *ᵖ Target) :=
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (h.toCore x).toCore
    supportedThomTriple E h.continuous_pairing a ρ U hU hcontrol hzero L hL hone
  have hτ (h : ContinuousHermitianMetric E) :
      h.supportedThomHom a.compactSupportClass = (A h).compactSupportClass := by
    let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
    let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (h.toCore x).toCore
    exact supportedThomHom_class E h.continuous_pairing a ρ U hU hcontrol hzero L hL hone
  rw [hτ, hτ]
  apply CompactSupportTriple.compactSupportClass_eq_of_homotopic
  let K : Set Z := {z | z.proj ∈ L ∧ z.snd = 0}
  have hK : IsCompact K := (A h₀).isCompact_control
  have hcontrolSubset (h : ContinuousHermitianMetric E) : (A h).control ⊆ K :=
    Set.Subset.refl _
  let e (h : ContinuousHermitianMetric E) := ((A h).enlarge K hK (hcontrolSubset h)).boundary
  have hsymbol (h : ContinuousHermitianMetric E) (z : (Kᶜ : Set Z)) (w : Source z.val.proj) :
      (e h).linearEquiv z w =
      letI := (h.toCore z.val.proj).toNormedAddCommGroup
      letI := InnerProductSpace.ofCore (h.toCore z.val.proj).toCore
      thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
        (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w :=
    (A h).enlarge_apply K hK (hcontrolSubset h) z w
  let : IsFiniteRank (Restrict (p *ᵖ Source) Kᶜ) := isFiniteRank_restrict _
  let : IsFiniteRank (Restrict (p *ᵖ Target) Kᶜ) := isFiniteRank_restrict _
  refine ⟨K, hK, hcontrolSubset h₀, hcontrolSubset h₁,
    IsoHomotopy.nonempty_of_convexCombination (e h₀) (e h₁) ?_⟩
  intro t z
  let h := h₀.convexCombination h₁ t
  have heq : ((1 - (t : ℝ) : ℝ) : ℂ) • ((e h₀).linearEquiv z).toLinearMap +
      ((t : ℝ) : ℂ) • ((e h₁).linearEquiv z).toLinearMap = ((e h).linearEquiv z).toLinearMap := by
    apply LinearMap.ext
    intro w
    have hm := LinearMap.congr_fun (thomTensorSymbol_metric_affine
      (a.datum.cutoffLinearMap ρ z.val.proj)
      (a.datum.inverse.cutoffLinearMap ρ z.val.proj) h₀ h₁ t z.val.proj z.val.snd) w
    exact ((hsymbol h z w).trans (hm.trans
      (congrArg₂ (fun u v ↦ ((1 - (t : ℝ) : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v)
        (hsymbol h₀ z w).symm (hsymbol h₁ z w).symm))).symm
  rw [heq]
  exact ((e h).linearEquiv z).bijective


end ExplicitMetric

section InstalledMetric

open scoped unitInterval TensorProduct

attribute [local instance] isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]

-- Keep both installed inner-product structures while comparing the original tensor triples.
/-- Exposing the original installed metric as data preserves the existing supported Thom map. -/
theorem supportedThomHom_ofInnerProduct
    (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2)) :
    (ofInnerProduct E hinner).supportedThomHom =
      AtiyahSinger.ComplexBundle.supportedThomHom E hinner := by
  /- Stage 1: the explicit Core obtained from the original inner-product instance
  has the same inner pairing on every original fiber. Its derived norm need not
  be definitionally the original norm, but both squared norms equal that same
  positive diagonal form. The additive and complex module structures agree.
  Stage 2: for one original support triple and one admissible cutoff, the two
  constructions have the same exterior parity bundles, control and forward
  tensor symbol. Equality of the forward fiber maps identifies the relative
  isomorphisms; inverse maps are then forced to agree. The original total-space
  topology has never changed, so these are equal triples in the same class map.
  Stage 3: their representative formulas give equal values on every original
  support representative. Surjectivity gives the displayed homomorphism equality.
  This comparison is not asserted merely by definitional equality of fiber norms. -/
  apply (existsUnique_supportedThomHom E hinner).choose_spec.2
  intro a ρ U hU hcontrol hzero L hL hone
  let modules : ∀ x, Module ℂ (E x) := fun _ ↦ inferInstance
  let oldTriple := supportedThomTriple E hinner a ρ U hU hcontrol hzero L hL hone
  let h := ContinuousHermitianMetric.ofInnerProduct E hinner
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
  let : ∀ x, Module ℂ (E x) := modules
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (h.toCore x).toCore
  change AtiyahSinger.ComplexBundle.supportedThomHom E h.continuous_pairing
    a.compactSupportClass = _
  rw [supportedThomHom_class E h.continuous_pairing a ρ U hU hcontrol hzero L hL hone]
  let newTriple := supportedThomTriple E h.continuous_pairing a ρ U hU hcontrol hzero L hL hone
  have htriple : newTriple = oldTriple := by
    change CompactSupportTriple.mk _ _ _ = CompactSupportTriple.mk _ _ _
    congr 1
    apply Iso.ext
    intro z
    apply LinearEquiv.ext
    intro w
    rfl
  let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  let S := fun x : X ↦
    (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let T := fun x : X ↦
    (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let : IsFiniteRank (p *ᵖ S) := isFiniteRank_pullback (E := S) p
  let : IsFiniteRank (p *ᵖ T) := isFiniteRank_pullback (E := T) p
  change newTriple.compactSupportClass = oldTriple.compactSupportClass
  rw [htriple]

end InstalledMetric

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
