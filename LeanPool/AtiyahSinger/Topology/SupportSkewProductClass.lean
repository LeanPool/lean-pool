/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportSkewProductNormalization
public import LeanPool.AtiyahSinger.Topology.SupportTripleHomotopy
public import LeanPool.AtiyahSinger.Topology.ThomTensorReassociation

/-!
# The supported product of two actual skew symbols

Public module ID: M2188.

A fixed compact enlargement supports the whole reciprocal-cutoff homotopy.
The terminal map is the positive-convention reciprocal block with negative
skew reverse maps. This sign is kept explicit for the Clifford comparison.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback

private def addHom {Z : Type*} [TopologicalSpace Z] {E F : Z → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (a b : Hom E F) (c : ℂ) : Hom E F where
  linearMap z := a.linearMap z + c • b.linearMap z
  continuous_total := by
    let p : C(TotalSpace Unit E, Z) := ⟨π Unit E, continuous_proj⟩
    have ha : Continuous (fun z : TotalSpace Unit E ↦
        (⟨z, a.linearMap z.proj z.snd⟩ : TotalSpace Unit (p *ᵖ F))) := by
      rw [(inducing_pullbackTotalSpaceEmbedding Unit F p).continuous_iff]
      exact continuous_id.prodMk a.continuous_total
    have hb : Continuous (fun z : TotalSpace Unit E ↦
        (⟨z, b.linearMap z.proj z.snd⟩ : TotalSpace Unit (p *ᵖ F))) := by
      rw [(inducing_pullbackTotalSpaceEmbedding Unit F p).continuous_iff]
      exact continuous_id.prodMk b.continuous_total
    exact (Pullback.continuous_lift Unit F p).comp
      (continuous_add_section (p *ᵖ F) _ _ ha
        (continuous_smul_section _ (ContinuousMap.const _ c) _ hb))

/-- The original reciprocal tensor block is continuous in the native tensor and sum bundles. -/
def reciprocalTensorHom {Z : Type*} [TopologicalSpace Z]
    {E₀ E₁ F₀ F₁ : Z → Type*}
    [∀ z, AddCommGroup (E₀ z)] [∀ z, Module ℂ (E₀ z)]
    [∀ z, AddCommGroup (E₁ z)] [∀ z, Module ℂ (E₁ z)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit E₀)] [IsFiniteRank E₀]
    [TopologicalSpace (TotalSpace Unit E₁)] [IsFiniteRank E₁]
    [TopologicalSpace (TotalSpace Unit F₀)] [IsFiniteRank F₀]
    [TopologicalSpace (TotalSpace Unit F₁)] [IsFiniteRank F₁]
    (d : Hom E₀ E₁) (d' : Hom E₁ E₀) (e : Hom F₀ F₁) (e' : Hom F₁ F₀) :
    Hom (fun z ↦ (E₀ z ⊗[ℂ] F₀ z) × (E₁ z ⊗[ℂ] F₁ z))
      (fun z ↦ (E₁ z ⊗[ℂ] F₀ z) × (E₀ z ⊗[ℂ] F₁ z)) where
  linearMap z := reciprocalTensorSymbol (d.linearMap z) (d'.linearMap z)
    (e.linearMap z) (e'.linearMap z)
  continuous_total := by
    let upper := addHom ((d.tensor (Hom.id _)).comp sumFst)
      (((Hom.id _).tensor e').comp sumSnd) (-1)
    let lower := addHom (((Hom.id _).tensor e).comp sumFst)
      ((d'.tensor (Hom.id _)).comp sumSnd) 1
    apply continuous_induced_rng.mpr
    apply (upper.continuous_total.prodMk lower.continuous_total).congr
    intro z
    apply Prod.ext <;> apply congrArg (TotalSpace.mk z.proj) <;>
      simp only [upper, lower, addHom, Hom.comp, Hom.tensor, Hom.id, sumFst, sumSnd,
        reciprocalTensorSymbol, LinearMap.prod_apply, LinearMap.coprod_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Function.prod, neg_one_smul, one_smul]

private theorem exists_cylinderPullbackHom {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {E F : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)]
    [TopologicalSpace (TotalSpace Unit F)]
    (f : C(Y, X))
    (d : Hom ((Prod.snd : I × X → X) *ᵖ E) ((Prod.snd : I × X → X) *ᵖ F)) :
    ∃ D : Hom ((Prod.snd : I × Y → Y) *ᵖ (f *ᵖ E))
      ((Prod.snd : I × Y → Y) *ᵖ (f *ᵖ F)),
      ∀ z, D.linearMap z = d.linearMap (z.1, f z.2) := by
  let pX : C(I × X, X) := ContinuousMap.snd
  let pY : C(I × Y, Y) := ContinuousMap.snd
  let q : C(I × Y, I × X) := ⟨fun z ↦ (z.1, f z.2),
    continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩
  let iE := (pullbackCompIso (E := E) f pY).trans
    (pullbackCompIso (E := E) pX q).symm
  let iF := (pullbackCompIso (E := F) f pY).trans
    (pullbackCompIso (E := F) pX q).symm
  have hiE (z : I × Y) (v : E (f z.2)) : iE.linearEquiv z v = v := by
    let e := (pullbackCompIso (E := E) pX q).linearEquiv z
    apply e.injective
    change e (e.symm _) = e v
    exact (e.apply_symm_apply _).trans
      ((pullbackCompIso_apply (E := E) f pY z v).trans
        (pullbackCompIso_apply (E := E) pX q z v).symm)
  have hiF (z : I × Y) (v : F (f z.2)) : (iF.linearEquiv z).symm v = v := by
    let e := (pullbackCompIso (E := F) f pY).linearEquiv z
    apply e.injective
    change e (e.symm _) = e v
    exact (e.apply_symm_apply _).trans
      ((pullbackCompIso_apply (E := F) pX q z v).trans
        (pullbackCompIso_apply (E := F) f pY z v).symm)
  refine ⟨iF.symm.toHom.comp ((d.pullback q).comp iE.toHom), ?_⟩
  intro z
  apply LinearMap.ext
  intro v
  change (iF.linearEquiv z).symm (d.linearMap (z.1, f z.2) (iE.linearEquiv z v)) = _
  exact (congrArg (fun w ↦ (iF.linearEquiv z).symm (d.linearMap (z.1, f z.2) w))
    (hiE z v)).trans (hiF z (d.linearMap (z.1, f z.2) v))


private theorem reciprocalTensorSymbol_bijective
    {A₀ A₁ B₀ B₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
    (f : B₀ →ₗ[ℂ] B₁) (f' : B₁ →ₗ[ℂ] B₀) (q q' : ℂ)
    (hd₀ : d'.comp d = q • LinearMap.id) (hd₁ : d.comp d' = q • LinearMap.id)
    (hf₀ : f'.comp f = q' • LinearMap.id) (hf₁ : f.comp f' = q' • LinearMap.id)
    (h : q + q' ≠ 0) : Function.Bijective (reciprocalTensorSymbol d d' f f') :=
  (reciprocalTensorSymbolEquiv d d' f f' q q' hd₀ hd₁ hf₀ hf₁ h).bijective

private theorem exists_reciprocal_cylinder_product
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A₀ A₁ : FiniteBundle X) (B₀ B₁ : FiniteBundle Y)
    (d : Hom ((Prod.snd : I × X → X) *ᵖ A₀.Fiber) ((Prod.snd : I × X → X) *ᵖ A₁.Fiber))
    (d' : Hom ((Prod.snd : I × X → X) *ᵖ A₁.Fiber) ((Prod.snd : I × X → X) *ᵖ A₀.Fiber))
    (f : Hom ((Prod.snd : I × Y → Y) *ᵖ B₀.Fiber) ((Prod.snd : I × Y → Y) *ᵖ B₁.Fiber))
    (f' : Hom ((Prod.snd : I × Y → Y) *ᵖ B₁.Fiber) ((Prod.snd : I × Y → Y) *ᵖ B₀.Fiber)) :
    let S := (pairedTensorProductBundle A₀ A₁ B₀ B₁).Fiber
    let T := (pairedTensorProductBundle A₁ A₀ B₀ B₁).Fiber
    ∃ family : Hom ((Prod.snd : I × (X × Y) → X × Y) *ᵖ S)
        ((Prod.snd : I × (X × Y) → X × Y) *ᵖ T),
      ∀ z, family.linearMap z =
        reciprocalTensorSymbol (d.linearMap (z.1, z.2.1)) (d'.linearMap (z.1, z.2.1))
          (f.linearMap (z.1, z.2.2)) (f'.linearMap (z.1, z.2.2)) := by
  intro S T
  let p : C(I × (X × Y), X × Y) := ContinuousMap.snd
  let p₁ : C(X × Y, X) := ContinuousMap.fst
  let p₂ : C(X × Y, Y) := ContinuousMap.snd
  let E₀ := (A₀.pullback p₁).Fiber
  let E₁ := (A₁.pullback p₁).Fiber
  let F₀ := (B₀.pullback p₂).Fiber
  let F₁ := (B₁.pullback p₂).Fiber
  let : IsFiniteRank ((Prod.snd : I × (X × Y) → X × Y) *ᵖ E₀) :=
    isFiniteRank_pullback p
  let : IsFiniteRank ((Prod.snd : I × (X × Y) → X × Y) *ᵖ E₁) :=
    isFiniteRank_pullback p
  let : IsFiniteRank ((Prod.snd : I × (X × Y) → X × Y) *ᵖ F₀) :=
    isFiniteRank_pullback p
  let : IsFiniteRank ((Prod.snd : I × (X × Y) → X × Y) *ᵖ F₁) :=
    isFiniteRank_pullback p
  -- Native pullback comparisons retain the same tensor vectors over the cylinder.
  obtain ⟨D, hD⟩ := exists_cylinderPullbackHom p₁ d
  obtain ⟨D', hD'⟩ := exists_cylinderPullbackHom p₁ d'
  obtain ⟨F, hF⟩ := exists_cylinderPullbackHom p₂ f
  obtain ⟨F', hF'⟩ := exists_cylinderPullbackHom p₂ f'
  obtain ⟨iS, hiS⟩ := tensorSum_pullback_comparison
    (E := E₀) (F := F₀) (G := E₁) (H := F₁) p
  obtain ⟨iT, hiT⟩ := tensorSum_pullback_comparison
    (E := E₁) (F := F₀) (G := E₀) (H := F₁) p
  let block := reciprocalTensorHom D D' F F'
  let family : Hom (p *ᵖ S)
      (p *ᵖ T) :=
    iT.toHom.comp (block.comp iS.symm.toHom)
  have hfamily (z : I × (X × Y)) : family.linearMap z =
      reciprocalTensorSymbol (d.linearMap (z.1, z.2.1)) (d'.linearMap (z.1, z.2.1))
        (f.linearMap (z.1, z.2.2)) (f'.linearMap (z.1, z.2.2)) := by
    apply LinearMap.ext
    intro v
    have hiSi : (iS.linearEquiv z).symm v = v := by
      apply (iS.linearEquiv z).injective
      exact ((iS.linearEquiv z).apply_symm_apply v).trans (hiS z v).symm
    change iT.linearEquiv z (block.linearMap z ((iS.linearEquiv z).symm v)) = _
    refine (hiT z _).trans ((congrArg (block.linearMap z) hiSi).trans ?_)
    change reciprocalTensorSymbol (D.linearMap z) (D'.linearMap z)
      (F.linearMap z) (F'.linearMap z) v = _
    rw [hD, hD', hF, hF']
    rfl
  exact ⟨family, hfamily⟩

private theorem reciprocalTensorSymbol_congr_maps
    {A₀ A₁ B₀ B₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    {a₀ a₁ : A₀ →ₗ[ℂ] A₁} {a₀' a₁' : A₁ →ₗ[ℂ] A₀}
    {b₀ b₁ : B₀ →ₗ[ℂ] B₁} {b₀' b₁' : B₁ →ₗ[ℂ] B₀}
    (ha : a₀ = a₁) (ha' : a₀' = a₁') (hb : b₀ = b₁) (hb' : b₀' = b₁') :
    reciprocalTensorSymbol a₀ a₀' b₀ b₀' = reciprocalTensorSymbol a₁ a₁' b₁ b₁' := by
  rw [ha, ha', hb, hb']

private theorem skew_affine_endpoints {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (a c : A →ₗ[ℂ] B) (a' c' : B →ₗ[ℂ] A)
    (d : I → A →ₗ[ℂ] B) (d' : I → B →ₗ[ℂ] A)
    (hd : ∀ t, d t = ((1 - (t : ℝ) : ℝ) : ℂ) • a + (t : ℂ) • c)
    (hd' : ∀ t, d' t = ((1 - (t : ℝ) : ℝ) : ℂ) • a' - (t : ℂ) • c') :
    (d 0 = a ∧ d' 0 = a') ∧ (d 1 = c ∧ d' 1 = -c') := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa using hd 0
  · simpa using hd' 0
  · simpa using hd 1
  · simpa using hd' 1

private theorem homotopic_of_cylinder_map
    {Z : Type*} [TopologicalSpace Z] {E F : Z → Type*}
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (a b : CompactSupportTriple E F) (K : Set Z) (hK : IsCompact K)
    (ha : a.control ⊆ K) (hb : b.control ⊆ K)
    (endpoint : ∀ z, E z →ₗ[ℂ] F z)
    (hend : ∀ z : (b.controlᶜ : Set Z),
      (b.boundary.linearEquiv z).toLinearMap = endpoint z.val) :
    let i : C((Kᶜ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (R : Hom ((Prod.snd : I × (Kᶜ : Set Z) → _) *ᵖ (i *ᵖ E))
          ((Prod.snd : I × (Kᶜ : Set Z) → _) *ᵖ (i *ᵖ F))),
      (∀ z, Function.Bijective (R.linearMap z)) →
      (∀ z : (Kᶜ : Set Z), R.linearMap (0, z) =
        (a.boundary.linearEquiv ⟨z.val, fun h ↦ z.property (ha h)⟩).toLinearMap) →
      (∀ z : (Kᶜ : Set Z), R.linearMap (1, z) = endpoint z.val) →
      a.Homotopic b := by
  intro i R hR h₀ h₁
  let p : C(I × (Kᶜ : Set Z), (Kᶜ : Set Z)) := ContinuousMap.snd
  let := isFiniteRank_pullback (E := E) i
  let := isFiniteRank_pullback (E := F) i
  let : IsFiniteRank ((Prod.snd : I × (Kᶜ : Set Z) → _) *ᵖ (i *ᵖ E)) :=
    isFiniteRank_pullback p
  let : IsFiniteRank ((Prod.snd : I × (Kᶜ : Set Z) → _) *ᵖ (i *ᵖ F)) :=
    isFiniteRank_pullback p
  refine ⟨K, hK, ha, hb, ⟨{
    iso := R.toIso hR
    map_zero := ?_
    map_one := ?_ }⟩⟩
  · intro z w
    exact (LinearMap.congr_fun (h₀ z) w).trans (a.enlarge_apply K hK ha z w).symm
  · intro z w
    have h := (h₁ z).trans (hend ⟨z.val, fun hx ↦ z.property (hb hx)⟩).symm
    exact (LinearMap.congr_fun h w).trans (b.enlarge_apply K hK hb z w).symm

/-- The actual positive tensor block of two skew symbols represents their supported product. -/
theorem SupportBundleTriple.compactSupportClass_externalProduct_of_skew
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (a : SupportBundleTriple X) (b : SupportBundleTriple Y)
    (c : Hom a.source.Fiber a.target.Fiber) (c' : Hom a.target.Fiber a.source.Fiber)
    (e : Hom b.source.Fiber b.target.Fiber) (e' : Hom b.target.Fiber b.source.Fiber)
    (r : X → ℝ) (s : Y → ℝ)
    (hc : ∀ x : (a.datum.controlᶜ : Set X),
      (a.datum.boundary.linearEquiv x).toLinearMap = c.linearMap x.val)
    (he : ∀ y : (b.datum.controlᶜ : Set Y),
      (b.datum.boundary.linearEquiv y).toLinearMap = e.linearMap y.val)
    (hcq : ∀ x, (c'.linearMap x).comp (c.linearMap x) = -(r x : ℂ) • LinearMap.id ∧
      (c.linearMap x).comp (c'.linearMap x) = -(r x : ℂ) • LinearMap.id)
    (heq : ∀ y, (e'.linearMap y).comp (e.linearMap y) = -(s y : ℂ) • LinearMap.id ∧
      (e.linearMap y).comp (e'.linearMap y) = -(s y : ℂ) • LinearMap.id)
    (hr : ∀ x, 0 ≤ r x) (hs : ∀ y, 0 ≤ s y)
    (hrpos : ∀ x ∉ a.datum.control, 0 < r x)
    (hspos : ∀ y ∉ b.datum.control, 0 < s y)
    (k : CompactSupportTriple (a.externalProductSource b).Fiber
      (a.externalProductTarget b).Fiber)
    (hkcontrol : k.control ⊆ a.datum.control ×ˢ b.datum.control)
    (hk : ∀ z : (k.controlᶜ : Set (X × Y)),
      (k.boundary.linearEquiv z).toLinearMap =
        reciprocalTensorSymbol (c.linearMap z.val.1) (-c'.linearMap z.val.1)
          (e.linearMap z.val.2) (-e'.linearMap z.val.2)) :
    k.compactSupportClass =
      compactSupportKZeroExternalProduct a.compactSupportClass b.compactSupportClass := by
  classical
  -- Choose one compact product control for the entire homotopy.
  obtain ⟨U, hU, haU, L, hL, hUL, ρ, hzero, hone⟩ :=
    exists_time_cutoff a.datum.control a.datum.isCompact_control
  obtain ⟨V, hV, hbV, M, hM, hVM, τ, hbzero, hbone⟩ :=
    exists_time_cutoff b.datum.control b.datum.isCompact_control
  obtain ⟨d, d', hd, hd', hdq, hdnonneg, hdpos⟩ :=
    a.datum.exists_skew_cutoff_homotopy c c' r hc hcq hr hrpos
      ρ U hU haU hzero L hUL hone
  obtain ⟨f, f', hf, hf', hfq, hfnonneg, hfpos⟩ :=
    b.datum.exists_skew_cutoff_homotopy e e' s he heq hs hspos
      τ V hV hbV hbzero M hVM hbone
  let q (z : I × X) : ℝ :=
    (1 - (z.1 : ℝ)) ^ 2 * (ρ z.2 : ℝ) ^ 2 +
      (z.1 : ℝ) * (1 - (z.1 : ℝ)) * (ρ z.2 : ℝ) * (1 + r z.2) +
      (z.1 : ℝ) ^ 2 * r z.2
  let q' (z : I × Y) : ℝ :=
    (1 - (z.1 : ℝ)) ^ 2 * (τ z.2 : ℝ) ^ 2 +
      (z.1 : ℝ) * (1 - (z.1 : ℝ)) * (τ z.2 : ℝ) * (1 + s z.2) +
      (z.1 : ℝ) ^ 2 * s z.2
  obtain ⟨family, hfamily⟩ :=
    exists_reciprocal_cylinder_product a.source a.target b.source b.target
      d d' f f'
  let K : Set (X × Y) := L ×ˢ M
  have hK : IsCompact K := hL.prod hM
  have hkK : k.control ⊆ K := fun z hz ↦
    ⟨hUL (haU (hkcontrol hz).1), hVM (hbV (hkcontrol hz).2)⟩
  let inc : C((Kᶜ : Set (X × Y)), X × Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hfamilyBij (z : I × (Kᶜ : Set (X × Y))) :
      Function.Bijective (family.linearMap (z.1, inc z.2)) := by
    have hpositive : 0 < q (z.1, z.2.val.1) + q' (z.1, z.2.val.2) := by
      rcases not_and_or.mp z.2.property with hx | hy
      · exact add_pos_of_pos_of_nonneg (hdpos (z.1, z.2.val.1) hx)
          (hfnonneg (z.1, z.2.val.2))
      · exact add_pos_of_nonneg_of_pos (hdnonneg (z.1, z.2.val.1))
          (hfpos (z.1, z.2.val.2) hy)
    have hnonzero : (q (z.1, z.2.val.1) : ℂ) + (q' (z.1, z.2.val.2) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hpositive)
    let zx : I × X := (z.1, z.2.val.1)
    let zy : I × Y := (z.1, z.2.val.2)
    let dForward := d.linearMap zx
    let dBackward := d'.linearMap zx
    let fForward := f.linearMap zy
    let fBackward := f'.linearMap zy
    let symbol := reciprocalTensorSymbol dForward dBackward fForward fBackward
    have hsymbol : Function.Bijective symbol :=
      reciprocalTensorSymbol_bijective dForward dBackward fForward fBackward (q zx : ℂ)
        (q' zy : ℂ) (hdq zx).1 (hdq zx).2 (hfq zy).1 (hfq zy).2 hnonzero
    exact (hfamily (z.1, inc z.2)).symm ▸ hsymbol
  obtain ⟨R, hR⟩ := exists_cylinderPullbackHom inc family
  have hbij (z : I × (Kᶜ : Set (X × Y))) : Function.Bijective (R.linearMap z) :=
    (hR z).symm ▸ hfamilyBij z
  let c₀ := supportedExternalProductTriple a b ρ U hU haU hzero L hL hone
    τ V hV hbV hbzero M hM hbone
  have haend (x : X) :=
    skew_affine_endpoints (a.datum.cutoffLinearMap ρ x) (c.linearMap x)
      (a.datum.inverse.cutoffLinearMap ρ x) (c'.linearMap x)
      (fun t ↦ d.linearMap (t, x)) (fun t ↦ d'.linearMap (t, x))
      (fun t ↦ hd (t, x)) (fun t ↦ hd' (t, x))
  have hbend (y : Y) :=
    skew_affine_endpoints (b.datum.cutoffLinearMap τ y) (e.linearMap y)
      (b.datum.inverse.cutoffLinearMap τ y) (e'.linearMap y)
      (fun t ↦ f.linearMap (t, y)) (fun t ↦ f'.linearMap (t, y))
      (fun t ↦ hf (t, y)) (fun t ↦ hf' (t, y))
  -- At time zero the maps are the prescribed cutoffs; at one the reverse maps are negative.
  let lastMap (z : X × Y) :
      (a.externalProductSource b).Fiber z →ₗ[ℂ] (a.externalProductTarget b).Fiber z :=
    reciprocalTensorSymbol (c.linearMap z.1) (-c'.linearMap z.1)
      (e.linearMap z.2) (-e'.linearMap z.2)
  have hhom : c₀.datum.Homotopic k := by
    apply homotopic_of_cylinder_map c₀.datum k K hK Set.Subset.rfl hkK lastMap hk R hbij
    · intro z
      have hx := (haend z.val.1).1
      have hy := (hbend z.val.2).1
      exact (hR (0, z)).trans ((hfamily (0, z.val)).trans
        (reciprocalTensorSymbol_congr_maps hx.1 hx.2 hy.1 hy.2))
    · intro z
      have hx := (haend z.val.1).2
      have hy := (hbend z.val.2).2
      exact (hR (1, z)).trans ((hfamily (1, z.val)).trans
        (reciprocalTensorSymbol_congr_maps hx.1 hx.2 hy.1 hy.2))
  calc
    k.compactSupportClass = c₀.datum.compactSupportClass :=
      (c₀.datum.compactSupportClass_eq_of_homotopic k hhom).symm
    _ = c₀.compactSupportClass :=
      compactSupportTriple_compactSupportClass_ofBoundary c₀.source c₀.target c₀.datum
    _ = compactSupportKZeroExternalProduct a.compactSupportClass b.compactSupportClass :=
      supportedExternalProductTriple_compactSupportClass a b ρ U hU haU hzero L hL hone
        τ V hV hbV hbzero M hM hbone

end AtiyahSinger.ComplexBundle
