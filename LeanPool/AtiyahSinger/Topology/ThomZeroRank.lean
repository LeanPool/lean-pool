/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.BundleSumTotalSpace
public import LeanPool.AtiyahSinger.Topology.HermitianSupportedThom
public import LeanPool.AtiyahSinger.Topology.ModelBundleTopology

/-!
# Zero-rank normalization of the supported Thom operator

The Thom operator for a zero bundle is transport along its zero-section
homeomorphism. The proof identifies the even exterior algebra with its scalar
unit and the odd exterior algebra with zero on each fiber.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The unit line has its product total-space topology. -/
local instance : TopologicalSpace (TotalSpace Unit (Bundle.Trivial X ℂ)) :=
  modelTopology ℂ (Bundle.Trivial X ℂ)

local instance : IsFiniteRank (Bundle.Trivial X ℂ) :=
  isFiniteRank_model ℂ (Bundle.Trivial X ℂ)

private theorem exists_unitTensorSumIso {P Q : X → Type _}
    [∀ x, AddCommGroup (P x)] [∀ x, Module ℂ (P x)]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)] [∀ x, Subsingleton (Q x)]
    [TopologicalSpace (TotalSpace Unit P)] [IsFiniteRank P]
    [TopologicalSpace (TotalSpace Unit Q)] [IsFiniteRank Q]
    (u : Iso (Bundle.Trivial X ℂ) P) (J K : FiniteBundle X) :
    ∃ e : Iso J.Fiber (fun x ↦ (J.Fiber x ⊗[ℂ] P x) × (K.Fiber x ⊗[ℂ] Q x)),
      ∀ x w, e.linearEquiv x w = (w ⊗ₜ[ℂ] u.linearEquiv x 1, 0) := by
  let T : X → Type _ := fun x ↦ J.Fiber x ⊗[ℂ] P x
  let Z : X → Type _ := fun x ↦ K.Fiber x ⊗[ℂ] Q x
  let l (x : X) : J.Fiber x ≃ₗ[ℂ] T x :=
    (TensorProduct.rid ℂ (J.Fiber x)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl ℂ (J.Fiber x)) (u.linearEquiv x))
  have hl (x : X) (w : J.Fiber x) : l x w = w ⊗ₜ[ℂ] u.linearEquiv x 1 := by
    change (TensorProduct.congr (LinearEquiv.refl ℂ (J.Fiber x)) (u.linearEquiv x))
      (w ⊗ₜ[ℂ] 1) = _
    rfl
  have hunit : Continuous (fun x : X ↦ (⟨x, u.linearEquiv x 1⟩ : TotalSpace Unit P)) := by
    have hscalar : Continuous (fun x : X ↦ (⟨x, (1 : ℂ)⟩ :
        TotalSpace Unit (Bundle.Trivial X ℂ))) := by
      apply (continuous_modelTotal_iff ℂ (Bundle.Trivial X ℂ) _).mpr
      exact (Bundle.Trivial.homeomorphProd X ℂ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact u.continuous_total.comp hscalar
  have htensor : Continuous (fun z : TotalSpace Unit J.Fiber ↦
      (⟨z.proj, z.snd ⊗ₜ[ℂ] u.linearEquiv z.proj 1⟩ : TotalSpace Unit T)) := by
    let D := TotalSpace Unit (fun x ↦ (Fin 1 → J.Fiber x) × (Fin 1 → P x))
    let : TopologicalSpace D := TopologicalSpace.induced
      (fun z : D ↦ (z.proj,
        (fun i : Fin 1 ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit J.Fiber)),
        (fun i : Fin 1 ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit P)))) inferInstance
    let lift (z : TotalSpace Unit J.Fiber) : D :=
      ⟨z.proj, (fun _ ↦ z.snd, fun _ ↦ u.linearEquiv z.proj 1)⟩
    have hL : Continuous lift := by
      apply continuous_induced_rng.mpr
      exact continuous_proj.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk
        (continuous_pi fun _ ↦ hunit.comp continuous_proj))
    have hgen : Continuous (fun z : D ↦
        (⟨z.proj, ∑ i : Fin 1, z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i⟩ : TotalSpace Unit T)) :=
      continuous_iSup_rng (i := 1) continuous_coinduced_rng
    simpa [lift, Function.comp_def] using hgen.comp hL
  let F : Hom J.Fiber (fun x ↦ T x × Z x) :=
    { linearMap x := (l x).toLinearMap.prod 0
      continuous_total := by
        have h := htensor.prodMk ((continuous_zero_section Z).comp continuous_proj)
        apply continuous_induced_rng.mpr
        exact h.congr (fun z ↦ by
          simp only [hl, LinearMap.prod_apply, LinearMap.zero_apply, Function.prod_apply,
            Function.comp_apply, LinearEquiv.coe_toLinearMap]) }
  have hbij (x : X) : Function.Bijective (F.linearMap x) := by
    constructor
    · intro v w h
      exact (l x).injective (congrArg Prod.fst h)
    · intro w
      refine ⟨(l x).symm w.1, ?_⟩
      exact Prod.ext ((l x).apply_symm_apply w.1) (Subsingleton.elim _ _)
  refine ⟨F.toIso hbij, ?_⟩
  intro x w
  change (l x w, 0) = _
  rw [hl]

private theorem exteriorParity_zeroBundle
    {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E] [∀ x, Subsingleton (E x)] :
    (∃ u : Iso (Bundle.Trivial X ℂ)
        (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0),
      ∀ x z, (u.linearEquiv x z).val = algebraMap ℂ (ExteriorAlgebra ℂ (E x)) z) ∧
    ∀ x, Subsingleton (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1) := by
  classical
  -- In a zero fiber every exterior generator vanishes, leaving exactly the scalar unit.
  have hsurj (x : X) : Function.Surjective (algebraMap ℂ (ExteriorAlgebra ℂ (E x))) := by
    intro a
    induction a using ExteriorAlgebra.induction with
    | algebraMap z => exact ⟨z, rfl⟩
    | ι v =>
      refine ⟨0, ?_⟩
      have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, map_zero, map_zero]
    | mul a b ha hb =>
      obtain ⟨z, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨z * w, map_mul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨z, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨z + w, map_add _ _ _⟩
  have hscalar (x : X) (z : ℂ) : algebraMap ℂ (ExteriorAlgebra ℂ (E x)) z ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0 :=
    SetLike.algebraMap_mem_graded (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x))) z
  -- Complementarity of the original grading forces its odd summand to be zero.
  have hodd (x : X) :
      Subsingleton (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1) := by
    apply Submodule.subsingleton_iff_eq_bot.mpr
    have htop : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0 = ⊤ := by
      apply top_unique
      intro a _
      obtain ⟨z, rfl⟩ := hsurj x a
      exact hscalar x z
    have hc := (CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm ℂ (E x))).inf_eq_bot
    simpa only [htop, top_inf_eq] using hc
  let evenMap (x : X) : ℂ →ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0 :=
    (Algebra.linearMap ℂ (ExteriorAlgebra ℂ (E x))).codRestrict _ (hscalar x)
  have hbij (x : X) : Function.Bijective (evenMap x) := by
    constructor
    · intro z w h
      exact (ExteriorAlgebra.algebraMap_leftInverse (E x)).injective
        (congrArg Subtype.val h)
    · intro a
      obtain ⟨z, hz⟩ := hsurj x a.val
      exact ⟨z, Subtype.ext hz⟩
  -- The degree-zero monomial generator preserves the actual scalar total-space topology.
  let T := TotalSpace Unit (Bundle.Trivial X ℂ)
  let A := TotalSpace Unit (fun x ↦ ExteriorAlgebra ℂ (E x))
  let D := TotalSpace Unit (fun x ↦ (Fin 1 → ℂ) × (∀ _ : Fin 1, Fin 0 → E x))
  let dtop : TopologicalSpace D := TopologicalSpace.induced
    (fun z : D ↦ (z.proj, z.snd.1,
      (fun (i : Fin 1) (j : Fin 0) ↦ (⟨z.proj, z.snd.2 i j⟩ : TotalSpace Unit E))))
    inferInstance
  let lift (z : T) : D := ⟨z.proj, (fun _ ↦ z.snd, fun _ j ↦ Fin.elim0 j)⟩
  have hcoords : Continuous (fun z : T ↦ (z.proj, z.snd)) :=
    ((unitTotalHomeomorph ℂ (Bundle.Trivial X ℂ)).trans
      (Bundle.Trivial.homeomorphProd X ℂ)).continuous
  have hlift : @Continuous T D _ dtop lift := by
    apply continuous_induced_rng.mpr
    apply hcoords.fst.prodMk
    apply Continuous.prodMk
    · exact continuous_pi (fun _ ↦ hcoords.snd)
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact Fin.elim0 j
  have hgen : @Continuous D A dtop exteriorTopology
      (fun z : D ↦ ⟨z.proj, ∑ i : Fin 1,
        z.snd.1 i • ExteriorAlgebra.ιMulti ℂ 0 (z.snd.2 i)⟩) :=
    continuous_iSup_rng (i := 1)
      (continuous_iSup_rng (i := fun _ : Fin 1 ↦ 0) continuous_coinduced_rng)
  have hunit : Continuous (fun z : T ↦
      (⟨z.proj, algebraMap ℂ (ExteriorAlgebra ℂ (E z.proj)) z.snd⟩ : A)) := by
    apply (hgen.comp hlift).congr
    intro z
    apply TotalSpace.ext
    · rfl
    apply heq_of_eq
    change (∑ i : Fin 1, z.snd • ExteriorAlgebra.ιMulti ℂ 0 _) = _
    simp [ExteriorAlgebra.ιMulti_zero_apply, Algebra.smul_def]
  -- Restrict the scalar map to even parity; finite-rank inverse continuity supplies the Iso.
  let f : Hom (Bundle.Trivial X ℂ)
      (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) :=
    { linearMap := evenMap
      continuous_total := by
        apply continuous_induced_rng.mpr
        exact hunit }
  exact ⟨⟨f.toIso hbij, fun _ _ ↦ rfl⟩, hodd⟩

variable [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]

-- Normalize the zero exterior fibers and the original zero-section homeomorphism.
/-- A zero-rank Thom operator is transport by the original zero-section homeomorphism. -/
theorem supportedThomHom_zeroRank (h : ContinuousHermitianMetric E)
    [∀ x, Subsingleton (E x)] :
    h.supportedThomHom = compactSupportKZeroHomeomorph (zeroSectionHomeomorph (E := E)) := by
  /- The original zero fibers have the scalar unit as their even exterior part and zero
  odd part. Their continuous tensor identifications carry the same cutoff triple to the
  original input triple pulled back by the inverse zero-section homeomorphism. -/
  have hzeroParity := exteriorParity_zeroBundle (E := E)
  -- Retain the positive unit and the original odd-zero comparison on every fiber.
  obtain ⟨u, _hu⟩ := hzeroParity.1
  let : ∀ x, Subsingleton (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1) :=
    hzeroParity.2
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (h.toCore x).toCore
  let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  have hp : IsProperMap p := (zeroSectionHomeomorph (E := E)).symm.isProperMap
  -- Compare each original support representative along the same proper zero-section inverse.
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := supportBundleTriple_compactSupportClass_surjective x
  obtain ⟨U, hU, hcontrol, L, hL, hUL, ρ, hzero, hone⟩ :=
    exists_time_cutoff a.datum.control a.datum.isCompact_control
  change ComplexBundle.supportedThomHom E h.continuous_pairing a.compactSupportClass =
    compactSupportKZeroPullback p hp a.compactSupportClass
  rw [supportedThomHom_class E h.continuous_pairing a ρ U hU hcontrol hzero L hL hone]
  have ha : a.datum.compactSupportClass = a.compactSupportClass :=
    compactSupportTriple_compactSupportClass_ofBoundary a.source a.target a.datum
  rw [← ha, ← a.datum.compactSupportClass_pullback p hp]
  let S : X → Type _ := fun x ↦
    (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let T : X → Type _ := fun x ↦
    (a.target.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      (a.source.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)
  let : IsFiniteRank (p *ᵖ S) := isFiniteRank_pullback (E := S) p
  let : IsFiniteRank (p *ᵖ T) := isFiniteRank_pullback (E := T) p
  let A := supportedThomTriple E h.continuous_pairing a ρ U hU hcontrol hzero L hL hone
  let B := a.datum.pullback p hp
  change A.compactSupportClass = B.compactSupportClass
  -- Tensoring the unit line gives the original coefficient bundles in both parities.
  obtain ⟨es, hes⟩ := exists_unitTensorSumIso (Q := fun x ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1) u a.source a.target
  obtain ⟨et, het⟩ := exists_unitTensorSumIso (Q := fun x ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1) u a.target a.source
  let K : Set (TotalSpace Unit E) := A.control
  have hK : IsCompact K := A.isCompact_control
  have hB : B.control ⊆ K := by
    intro z hz
    exact ⟨hUL (hcontrol hz), Subsingleton.elim _ _⟩
  symm
  apply CompactSupportTriple.compactSupportClass_eq_of_boundary_restrictions B A
    (es.pullback p) (et.pullback p) K hK hB (Set.Subset.refl _)
  intro z w
  have hxL : z.val.proj ∉ L := fun hx ↦ z.property ⟨hx, Subsingleton.elim _ _⟩
  have hxa : z.val.proj ∉ a.datum.control := fun hx ↦ hxL (hUL (hcontrol hx))
  -- Off the common compact control rho is one, so the forward boundary is unchanged.
  have hsymbol : et.linearEquiv z.val.proj
      (a.datum.boundary.linearEquiv ⟨z.val.proj, hxa⟩ w) =
      A.boundary.linearEquiv ⟨z.val, z.property⟩ (es.linearEquiv z.val.proj w) := by
    change et.linearEquiv z.val.proj (a.datum.boundary.linearEquiv ⟨z.val.proj, hxa⟩ w) =
      thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
        (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd
          (es.linearEquiv z.val.proj w)
    let d := a.datum.cutoffLinearMap ρ z.val.proj
    let d' := a.datum.inverse.cutoffLinearMap ρ z.val.proj
    let c := a.datum.boundary.linearEquiv ⟨z.val.proj, hxa⟩ w
    let u₁ := u.linearEquiv z.val.proj 1
    have hd : d w = c := by
      refine (a.datum.cutoffLinearMap_apply_of_not_mem ρ z.val.proj hxa w).trans ?_
      simp only [hone z.val.proj hxL, Set.Icc.coe_one, Complex.ofReal_one, one_smul]
      rfl
    have hsymbol₀ :
        (c ⊗ₜ[ℂ] u₁, 0) = thomTensorSymbol d d' z.val.snd (w ⊗ₜ[ℂ] u₁, 0) := by
      apply Prod.ext
      · simp only [thomTensorSymbol, LinearMap.prod_apply, Function.prod,
          LinearMap.coprod_apply, map_zero, add_zero]
        exact (congrArg (fun v : a.target.Fiber z.val.proj ↦ v ⊗ₜ[ℂ] u₁) hd.symm).trans
          (TensorProduct.map_tmul d LinearMap.id w u₁).symm
      · exact Subsingleton.elim _ _
    exact (het z.val.proj c).trans
      (hsymbol₀.trans (congrArg (thomTensorSymbol d d' z.val.snd) (hes z.val.proj w)).symm)
  have hboundary :
      B.boundary.linearEquiv ⟨z.val, fun hx ↦ z.property (hB hx)⟩ w =
        a.datum.boundary.linearEquiv ⟨z.val.proj, hxa⟩ w :=
    a.datum.pullback_apply p hp ⟨z.val, fun hx ↦ z.property (hB hx)⟩ w
  clear_value A B
  exact (congrArg (et.linearEquiv z.val.proj) hboundary).trans hsymbol


end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
