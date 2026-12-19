/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.AssociatedBundleProduct
public import LeanPool.AtiyahSinger.Topology.AssociatedSupportKZero
public import LeanPool.AtiyahSinger.Topology.EquivariantKExternalProduct
public import LeanPool.AtiyahSinger.Topology.EquivariantOpenBundleGluing

/-!
# Associated descent of the equivariant external product

Public module ID: M1552.

The associated quotient of X times Y maps into the product of the two associated
spaces by retaining the same principal representative. Its image is the closed
fiber product over B. The existing equivariant external product descends to the
proper pullback of the ordinary external product along this exact map.

Sources: SG III.13, pp.251--252, and Appendix C.1; KA II.5.21--5.22 for the
graded product. The exact representative comparison on the associated fiber
product is a supplementary argument. Compact G supplies the invariant cutoffs
in the existing equivariant product. Compact Hausdorff B gives compact descended
controls. The individual bundle projections need not be proper. This is a
topological product comparison, not the sphere-bundle analytic index formula.
The explicit same-representative bundle comparisons and the original support-product
compatibility are proved below.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped TensorProduct unitInterval

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  isFiniteRank_associatedEquivariant tensorTopology isFiniteRank_tensor isFiniteRank_pullback
  sumTopology isFiniteRank_sum

variable {G P B X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace P] [TopologicalSpace B]
  [MulAction Gᵐᵒᵖ P] [ContinuousSMul Gᵐᵒᵖ P] {projection : P → B}
  [CompactSpace B] [T2Space B]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [LocallyCompactSpace Y] [T2Space Y]

omit [CompactSpace G] [CompactSpace B] [T2Space B]
  [LocallyCompactSpace Y] [T2Space Y] in
/-- The associated bundle of an equivariant pullback is the original pullback of the
associated bundle, with its map evaluated at the same principal representative. -/
theorem exists_associatedEquivariantFiber_pullback_iso {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (hP : IsPrincipalBundle G projection) (f : C(X, Y))
    (heq : ∀ (g : G) (x : X), f (g • x) = g • f x) (E : Y → Type)
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [TopologicalSpace (Bundle.TotalSpace Unit E)] [IsFiniteRank E]
    (action : EquivariantStructure G E) :
    let q := associatedBundleMap (P := P) f heq
    letI := isFiniteRank_pullback (E := E) f
    letI := associatedEquivariantFiberAddCommGroup hP action
    letI := associatedEquivariantFiberModule hP action
    letI := associatedEquivariantTotalTopology hP action
    letI := associatedEquivariantFiberAddCommGroup hP (action.pullback f heq)
    letI := associatedEquivariantFiberModule hP (action.pullback f heq)
    letI := associatedEquivariantTotalTopology hP (action.pullback f heq)
    ∃ u : Iso (AssociatedEquivariantFiber hP (action.pullback f heq))
        ((q : AssociatedBundle G P X → AssociatedBundle G P Y) *ᵖ
          (AssociatedEquivariantFiber hP action)),
      ∀ (p : P) (x : X) {z : AssociatedBundle G P X}
        (hz : associatedBundleMk G P X p x = z) (v : E (f x)),
        u.linearEquiv z
            (associatedEquivariantFiberMk hP (action.pullback f heq) p x hz v) =
          associatedEquivariantFiberMk hP action p (f x) (congrArg q hz) v := by
  let q := associatedBundleMap (P := P) f heq
  let := isFiniteRank_pullback (E := E) f
  let := associatedEquivariantFiberAddCommGroup hP action
  let := associatedEquivariantFiberModule hP action
  let := associatedEquivariantTotalTopology hP action
  let := associatedEquivariantFiberAddCommGroup hP (action.pullback f heq)
  let := associatedEquivariantFiberModule hP (action.pullback f heq)
  let := associatedEquivariantTotalTopology hP (action.pullback f heq)
  let := isFiniteRank_associatedEquivariant hP action
  let := isFiniteRank_associatedEquivariant hP (action.pullback f heq)
  let := isFiniteRank_pullback (E := AssociatedEquivariantFiber hP action) q
  let ρ := action.pullback f heq
  let : MulAction G (Bundle.TotalSpace Unit E) := action.toMulAction
  let : MulAction G (Bundle.TotalSpace Unit ((f : X → Y) *ᵖ E)) := ρ.toMulAction
  let : ContinuousSMul G (Bundle.TotalSpace Unit E) := ⟨action.continuous_action⟩
  let : ContinuousSMul G (Bundle.TotalSpace Unit ((f : X → Y) *ᵖ E)) :=
    ⟨ρ.continuous_action⟩
  have htotal (g : G) (w : Bundle.TotalSpace Unit ((f : X → Y) *ᵖ E)) :
      Bundle.Pullback.lift f (g • w) = g • Bundle.Pullback.lift f w := by
    have hcast (a b : Y) (hab : a = b) (L : E (f w.proj) →ₗ[ℂ] E b) :
        (⟨a, (Eq.mpr (congrArg (fun x ↦ E (f w.proj) →ₗ[ℂ] E x) hab) L) w.snd⟩ :
          Bundle.TotalSpace Unit E) = ⟨b, L w.snd⟩ := by
      subst b
      rfl
    exact hcast (f (g • w.proj)) (g • f w.proj) (heq g w.proj)
      (action.linearMap g (f w.proj))
  let Q := associatedBundleMap (P := P)
    ⟨Bundle.Pullback.lift f, Pullback.continuous_lift Unit E f⟩ htotal
  have hproj (w : AssociatedBundle G P (Bundle.TotalSpace Unit ((f : X → Y) *ᵖ E))) :
      associatedEquivariantProjection action (Q w) =
        q (associatedEquivariantProjection ρ w) := by
    induction w using Quotient.inductionOn with
    | h w => rfl
  let fiberMap (z : AssociatedBundle G P X) (v : AssociatedEquivariantFiber hP ρ z) :
      AssociatedEquivariantFiber hP action (q z) :=
    ⟨Q v.val, (hproj v.val).trans (congrArg q v.property)⟩
  have hformula (p : P) (x : X) {z : AssociatedBundle G P X}
      (hz : associatedBundleMk G P X p x = z) (v : E (f x)) :
      fiberMap z (associatedEquivariantFiberMk hP ρ p x hz v) =
        associatedEquivariantFiberMk hP action p (f x) (congrArg q hz) v := rfl
  -- Common original representatives prove linearity and bijectivity of this exact map.
  have hlinear (z : AssociatedBundle G P X) : IsLinearMap ℂ (fiberMap z) := by
    let p := (Quotient.out z).1
    let x := (Quotient.out z).2
    have hz : associatedBundleMk G P X p x = z := Quotient.out_eq z
    have hE := associatedEquivariantFiberMk_isLinear hP ρ p x hz
    have hF := associatedEquivariantFiberMk_isLinear hP action p (f x) (congrArg q hz)
    have hsurj := (associatedEquivariantFiberMk_bijective hP ρ p x hz).2
    constructor
    · intro u v
      obtain ⟨u₀, rfl⟩ := hsurj u
      obtain ⟨v₀, rfl⟩ := hsurj v
      rw [← hE.map_add]
      exact (hformula p x hz (u₀ + v₀)).trans ((hF.map_add u₀ v₀).trans
        (congrArg₂ (· + ·) (hformula p x hz u₀).symm (hformula p x hz v₀).symm))
    · intro c v
      obtain ⟨v₀, rfl⟩ := hsurj v
      rw [← hE.map_smul]
      exact (hformula p x hz (c • v₀)).trans ((hF.map_smul c v₀).trans
        (congrArg (c • ·) (hformula p x hz v₀).symm))
  have hbij (z : AssociatedBundle G P X) : Function.Bijective (fiberMap z) := by
    let p := (Quotient.out z).1
    let x := (Quotient.out z).2
    have hz : associatedBundleMk G P X p x = z := Quotient.out_eq z
    have hE := associatedEquivariantFiberMk_bijective hP ρ p x hz
    have hF := associatedEquivariantFiberMk_bijective hP action p (f x) (congrArg q hz)
    constructor
    · intro u v huv
      obtain ⟨u₀, rfl⟩ := hE.2 u
      obtain ⟨v₀, rfl⟩ := hE.2 v
      have hv := (hformula p x hz u₀).symm.trans (huv.trans (hformula p x hz v₀))
      exact congrArg (associatedEquivariantFiberMk hP ρ p x hz) (hF.1 hv)
    · intro v
      obtain ⟨v₀, rfl⟩ := hF.2 v
      exact ⟨associatedEquivariantFiberMk hP ρ p x hz v₀, hformula p x hz v₀⟩
  -- Native pullback topology records the base and the original associated total vector.
  let HE := associatedEquivariantTotalHomeomorph hP ρ
  let HF := associatedEquivariantTotalHomeomorph hP action
  have hcontinuous : Continuous
      (fun w : Bundle.TotalSpace Unit (AssociatedEquivariantFiber hP ρ) ↦
        (⟨w.proj, fiberMap w.proj w.snd⟩ : Bundle.TotalSpace Unit
          ((q : AssociatedBundle G P X → AssociatedBundle G P Y) *ᵖ
            (AssociatedEquivariantFiber hP action)))) := by
    apply (inducing_pullbackTotalSpaceEmbedding Unit
      (AssociatedEquivariantFiber hP action) q).continuous_iff.mpr
    apply (continuous_proj (E := AssociatedEquivariantFiber hP ρ)).prodMk
    have hc := HF.symm.continuous_toFun.comp (Q.continuous.comp HE.continuous_toFun)
    apply hc.congr
    intro w
    apply HF.injective
    exact HF.apply_symm_apply (Q w.snd.val)
  let u : Hom (AssociatedEquivariantFiber hP ρ)
      ((q : AssociatedBundle G P X → AssociatedBundle G P Y) *ᵖ
        (AssociatedEquivariantFiber hP action)) :=
    { linearMap z := IsLinearMap.mk' (fiberMap z) (hlinear z)
      continuous_total := hcontinuous }
  exact ⟨u.toIso hbij, hformula⟩

omit [CompactSpace G] [CompactSpace B] [T2Space B]
  [LocallyCompactSpace Y] [T2Space Y] in
/-- Associated descent preserves direct sums with the original common representative
in both summands and the original quotient and sum topologies. -/
theorem exists_associatedEquivariantFiber_sum_iso (hP : IsPrincipalBundle G projection)
    (E F : Y → Type)
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (action : EquivariantStructure G E) (τ : EquivariantStructure G F) :
    let := sumTopology (E := E) (F := F)
    let := isFiniteRank_sum (E := E) (F := F)
    let := sumTopology (E := AssociatedEquivariantFiber hP action)
      (F := AssociatedEquivariantFiber hP τ)
    let := isFiniteRank_sum (E := AssociatedEquivariantFiber hP action)
      (F := AssociatedEquivariantFiber hP τ)
    ∃ u : Iso (AssociatedEquivariantFiber hP (action.sum τ))
        (AssociatedEquivariantFiber hP action ×ᵇ AssociatedEquivariantFiber hP τ),
      ∀ (p : P) (y : Y) {z : AssociatedBundle G P Y} (hz : associatedBundleMk G P Y p y = z)
        (w : E y × F y),
        u.linearEquiv z (associatedEquivariantFiberMk hP (action.sum τ) p y hz w) =
          (associatedEquivariantFiberMk hP action p y hz w.1,
            associatedEquivariantFiberMk hP τ p y hz w.2) := by
  let := sumTopology (E := E) (F := F)
  let := isFiniteRank_sum (E := E) (F := F)
  let := sumTopology (E := AssociatedEquivariantFiber hP action)
    (F := AssociatedEquivariantFiber hP τ)
  let := isFiniteRank_sum (E := AssociatedEquivariantFiber hP action)
    (F := AssociatedEquivariantFiber hP τ)
  let l := associatedEquivariantHom hP (action.sum τ) action
    (sumFst (E := E) (F := F)) (fun _ _ _ ↦ rfl)
  let r := associatedEquivariantHom hP (action.sum τ) τ
    (sumSnd (E := E) (F := F)) (fun _ _ _ ↦ rfl)
  let a : Hom (AssociatedEquivariantFiber hP (action.sum τ))
      (AssociatedEquivariantFiber hP action ×ᵇ AssociatedEquivariantFiber hP τ) :=
    { linearMap z := (l.linearMap z).prod (r.linearMap z)
      continuous_total := continuous_induced_rng.mpr
        (l.continuous_total.prodMk r.continuous_total) }
  have hformula (p : P) (y : Y) {z : AssociatedBundle G P Y}
      (hz : associatedBundleMk G P Y p y = z) (w : E y × F y) :
      a.linearMap z (associatedEquivariantFiberMk hP (action.sum τ) p y hz w) =
        (associatedEquivariantFiberMk hP action p y hz w.1,
          associatedEquivariantFiberMk hP τ p y hz w.2) := by
    exact Prod.ext
      (associatedEquivariantHom_apply hP (action.sum τ) action
        (sumFst (E := E) (F := F)) (fun _ _ _ ↦ rfl) p y hz w)
      (associatedEquivariantHom_apply hP (action.sum τ) τ
        (sumSnd (E := E) (F := F)) (fun _ _ _ ↦ rfl) p y hz w)
  have hbij (z : AssociatedBundle G P Y) : Function.Bijective (a.linearMap z) := by
    let p := (Quotient.out z).1
    let y := (Quotient.out z).2
    have hz : associatedBundleMk G P Y p y = z := Quotient.out_eq z
    have hsource := associatedEquivariantFiberMk_bijective hP (action.sum τ) p y hz
    have hleft := associatedEquivariantFiberMk_bijective hP action p y hz
    have hright := associatedEquivariantFiberMk_bijective hP τ p y hz
    constructor
    · intro v w hvw
      obtain ⟨v₀, rfl⟩ := hsource.2 v
      obtain ⟨w₀, rfl⟩ := hsource.2 w
      rw [hformula, hformula] at hvw
      exact congrArg (associatedEquivariantFiberMk hP (action.sum τ) p y hz)
        (Prod.ext (hleft.1 (congrArg Prod.fst hvw))
          (hright.1 (congrArg Prod.snd hvw)))
    · rintro ⟨v, w⟩
      obtain ⟨v₀, rfl⟩ := hleft.2 v
      obtain ⟨w₀, rfl⟩ := hright.2 w
      exact ⟨associatedEquivariantFiberMk hP (action.sum τ) p y hz (v₀, w₀),
        hformula p y hz (v₀, w₀)⟩
  exact ⟨a.toIso hbij, hformula⟩

omit [CompactSpace G] [CompactSpace B] [T2Space B]
  [LocallyCompactSpace Y] [T2Space Y] in
-- Retain the original quotient and tensor topologies through the finite-rank inverse.
/-- Associated descent preserves tensor products using the same principal representative
in both factors, with the original diagonal action and tensor topology. -/
theorem exists_associatedEquivariantFiber_tensor_iso (hP : IsPrincipalBundle G projection)
    (J K : FiniteBundle Y) (action : EquivariantStructure G J.Fiber)
    (τ : EquivariantStructure G K.Fiber) :
    ∃ e : Iso (AssociatedEquivariantFiber hP (action.tensor τ))
        (fun z ↦ AssociatedEquivariantFiber hP action z ⊗[ℂ]
          AssociatedEquivariantFiber hP τ z),
      ∀ (p : P) (y : Y) {z : AssociatedBundle G P Y}
        (hz : associatedBundleMk G P Y p y = z) (u : J.Fiber y) (v : K.Fiber y),
        e.linearEquiv z (associatedEquivariantFiberMk hP (action.tensor τ) p y hz (u ⊗ₜ[ℂ] v)) =
          associatedEquivariantFiberMk hP action p y hz u ⊗ₜ[ℂ]
            associatedEquivariantFiberMk hP τ p y hz v := by
  classical
  let Z := AssociatedBundle G P Y
  let A := AssociatedEquivariantFiber hP action
  let B := AssociatedEquivariantFiber hP τ
  let T := AssociatedEquivariantFiber hP (action.tensor τ)
  let mkJ (p : P) (y : Y) {z : Z} (hz : associatedBundleMk G P Y p y = z) :=
    LinearEquiv.ofBijective
      (IsLinearMap.mk' (associatedEquivariantFiberMk hP action p y hz)
        (associatedEquivariantFiberMk_isLinear hP action p y hz))
      (associatedEquivariantFiberMk_bijective hP action p y hz)
  let mkK (p : P) (y : Y) {z : Z} (hz : associatedBundleMk G P Y p y = z) :=
    LinearEquiv.ofBijective
      (IsLinearMap.mk' (associatedEquivariantFiberMk hP τ p y hz)
        (associatedEquivariantFiberMk_isLinear hP τ p y hz))
      (associatedEquivariantFiberMk_bijective hP τ p y hz)
  let mkT (p : P) (y : Y) {z : Z} (hz : associatedBundleMk G P Y p y = z) :=
    LinearEquiv.ofBijective
      (IsLinearMap.mk' (associatedEquivariantFiberMk hP (action.tensor τ) p y hz)
        (associatedEquivariantFiberMk_isLinear hP (action.tensor τ) p y hz))
      (associatedEquivariantFiberMk_bijective hP (action.tensor τ) p y hz)
  let c (z : Z) : T z ≃ₗ[ℂ] A z ⊗[ℂ] B z :=
    (mkT (Quotient.out z).1 (Quotient.out z).2 (Quotient.out_eq z)).symm.trans
      (TensorProduct.congr
        (mkJ (Quotient.out z).1 (Quotient.out z).2 (Quotient.out_eq z))
        (mkK (Quotient.out z).1 (Quotient.out z).2 (Quotient.out_eq z)))
  -- One orbit relation transports both factors and the common principal point.
  have formula (p : P) (y : Y) {z : Z} (hz : associatedBundleMk G P Y p y = z)
      (u : J.Fiber y) (v : K.Fiber y) :
      c z (associatedEquivariantFiberMk hP (action.tensor τ) p y hz (u ⊗ₜ[ℂ] v)) =
        associatedEquivariantFiberMk hP action p y hz u ⊗ₜ[ℂ]
          associatedEquivariantFiberMk hP τ p y hz v := by
    let : MulAction G (TotalSpace Unit J.Fiber) := action.toMulAction
    let : MulAction G (TotalSpace Unit K.Fiber) := τ.toMulAction
    let : MulAction G (TotalSpace Unit (J.tensor K).Fiber) := (action.tensor τ).toMulAction
    obtain ⟨g, hg⟩ := Quotient.exact (hz.trans (Quotient.out_eq z).symm)
    have hp : (Quotient.out z).1 = MulOpposite.op g • p := congrArg Prod.fst hg
    have hy : g⁻¹ • y = (Quotient.out z).2 := (congrArg Prod.snd hg).symm
    let u' := cast (congrArg J.Fiber hy) (action.linearMap g⁻¹ y u)
    let v' := cast (congrArg K.Fiber hy) (τ.linearMap g⁻¹ y v)
    have castTensor {y₀ y₁ : Y} (h : y₀ = y₁) (u : J.Fiber y₀) (v : K.Fiber y₀) :
        (⟨y₁, cast (congrArg J.Fiber h) u ⊗ₜ[ℂ] cast (congrArg K.Fiber h) v⟩ :
          TotalSpace Unit (J.tensor K).Fiber) = ⟨y₀, u ⊗ₜ[ℂ] v⟩ := by
      subst y₁
      rfl
    have hT : associatedEquivariantFiberMk hP (action.tensor τ) p y hz (u ⊗ₜ[ℂ] v) =
        mkT (Quotient.out z).1 (Quotient.out z).2 (Quotient.out_eq z) (u' ⊗ₜ[ℂ] v') := by
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨g, Prod.ext hp ?_⟩
      change (⟨(Quotient.out z).2, u' ⊗ₜ[ℂ] v'⟩ : TotalSpace Unit (J.tensor K).Fiber) =
        ⟨g⁻¹ • y, TensorProduct.map (action.linearMap g⁻¹ y) (τ.linearMap g⁻¹ y)
          (u ⊗ₜ[ℂ] v)⟩
      rw [TensorProduct.map_tmul]
      exact castTensor hy _ _
    have hJ : associatedEquivariantFiberMk hP action p y hz u =
        mkJ (Quotient.out z).1 (Quotient.out z).2 (Quotient.out_eq z) u' := by
      apply Subtype.ext
      apply Quotient.sound
      exact ⟨g, Prod.ext hp (TotalSpace.mk_cast (F := Unit) (E := J.Fiber)
        hy (action.linearMap g⁻¹ y u))⟩
    have hK : associatedEquivariantFiberMk hP τ p y hz v =
        mkK (Quotient.out z).1 (Quotient.out z).2 (Quotient.out_eq z) v' := by
      apply Subtype.ext
      apply Quotient.sound
      exact ⟨g, Prod.ext hp (TotalSpace.mk_cast (F := Unit) (E := K.Fiber)
        hy (τ.linearMap g⁻¹ y v))⟩
    rw [hT, hJ, hK]
    change TensorProduct.congr _ _ ((mkT _ _ _).symm ((mkT _ _ _) _)) = _
    rw [LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul]
  -- Form the continuous tensor map before descending through the original quotient.
  let s : C(P × Y, Y) := ContinuousMap.snd
  let m : C(P × Y, Z) := ⟨fun z ↦ associatedBundleMk G P Y z.1 z.2, continuous_quot_mk⟩
  have liftHom (L : FiniteBundle Y) (ρ : EquivariantStructure G L.Fiber) :
      ∃ u : Hom ((s : P × Y → Y) *ᵖ L.Fiber)
          ((m : P × Y → Z) *ᵖ (AssociatedEquivariantFiber hP ρ)),
        ∀ z w, u.linearMap z w = associatedEquivariantFiberMk hP ρ z.1 z.2 rfl w := by
    refine ⟨
      { linearMap z := IsLinearMap.mk' _
          (associatedEquivariantFiberMk_isLinear hP ρ z.1 z.2 rfl)
        continuous_total := ?_ }, fun _ _ ↦ rfl⟩
    let D := TotalSpace Unit ((s : P × Y → Y) *ᵖ L.Fiber)
    have hb : Continuous (fun z : D ↦ z.proj) := Pullback.continuous_proj Unit _ s
    have hl : Continuous (fun z : D ↦ (⟨z.proj.2, z.snd⟩ : TotalSpace Unit L.Fiber)) :=
      Pullback.continuous_lift Unit _ s
    have hc := (associatedEquivariantTotalHomeomorph hP ρ).symm.continuous.comp
      (continuous_quot_mk.comp (hb.fst.prodMk hl))
    rw [(inducing_pullbackTotalSpaceEmbedding Unit
      (AssociatedEquivariantFiber hP ρ) (m : P × Y → Z)).continuous_iff]
    exact hb.prodMk hc
  obtain ⟨uJ, huJ⟩ := liftHom J action
  obtain ⟨uK, huK⟩ := liftHom K τ
  let liftMap := (pullbackTensorIso (E := A) (F := B) m).symm.toHom.comp
    ((uJ.tensor uK).comp
      (pullbackTensorIso (E := J.Fiber) (F := K.Fiber) s).toHom)
  have liftFormula (p : P) (y : Y) (t : J.Fiber y ⊗[ℂ] K.Fiber y) :
      liftMap.linearMap (p, y) t = c (associatedBundleMk G P Y p y)
        (associatedEquivariantFiberMk hP (action.tensor τ) p y rfl t) := by
    let z := associatedBundleMk G P Y p y
    let l : J.Fiber y →ₗ[ℂ] A z := uJ.linearMap (p, y)
    let r : K.Fiber y →ₗ[ℂ] B z := uK.linearMap (p, y)
    let target := (c z).toLinearMap.comp (mkT p y rfl).toLinearMap
    change TensorProduct.map l r t = target t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      exact (TensorProduct.map_tmul l r u v).trans
        ((congrArg₂ (fun (a : A z) (b : B z) ↦ a ⊗ₜ[ℂ] b)
          (huJ (p, y) u) (huK (p, y) v)).trans (formula p y rfl u v).symm)
    | add t w ht hw =>
      exact ((TensorProduct.map l r).map_add t w).trans
        ((congrArg₂ (· + ·) ht hw).trans (target.map_add t w).symm)
  have hc : Continuous (fun d : P × TotalSpace Unit (J.tensor K).Fiber ↦
      (⟨associatedBundleMk G P Y d.1 d.2.proj,
        c (associatedBundleMk G P Y d.1 d.2.proj)
          (associatedEquivariantFiberMk hP (action.tensor τ) d.1 d.2.proj rfl d.2.snd)⟩ :
        TotalSpace Unit (fun z : Z ↦ A z ⊗[ℂ] B z))) := by
    let D := P × TotalSpace Unit (J.tensor K).Fiber
    let intoPullback (d : D) : TotalSpace Unit ((s : P × Y → Y) *ᵖ (J.tensor K).Fiber) :=
      ⟨(d.1, d.2.proj), d.2.snd⟩
    have hi : Continuous intoPullback := by
      rw [(inducing_pullbackTotalSpaceEmbedding Unit (J.tensor K).Fiber
        (s : P × Y → Y)).continuous_iff]
      exact (continuous_fst.prodMk ((continuous_proj (E := (J.tensor K).Fiber)).comp
        continuous_snd)).prodMk continuous_snd
    have hl := (Pullback.continuous_lift Unit (fun z : Z ↦ A z ⊗[ℂ] B z)
      (m : P × Y → Z)).comp (liftMap.continuous_total.comp hi)
    apply hl.congr
    intro d
    exact congrArg (fun w ↦ (⟨associatedBundleMk G P Y d.1 d.2.proj, w⟩ :
      TotalSpace Unit (fun z : Z ↦ A z ⊗[ℂ] B z))) (liftFormula d.1 d.2.proj d.2.snd)
  let a : Hom T (fun z : Z ↦ A z ⊗[ℂ] B z) :=
    { linearMap z := (c z).toLinearMap
      continuous_total := by
        let : MulAction G (TotalSpace Unit (J.tensor K).Fiber) := (action.tensor τ).toMulAction
        let : ContinuousSMul G (TotalSpace Unit (J.tensor K).Fiber) :=
          ⟨(action.tensor τ).continuous_action⟩
        let H := associatedEquivariantTotalHomeomorph hP (action.tensor τ)
        have hquot : Continuous (fun z : AssociatedBundle G P
            (TotalSpace Unit (J.tensor K).Fiber) ↦
            (⟨(H.symm z).proj, c (H.symm z).proj (H.symm z).snd⟩ :
              TotalSpace Unit (fun z : Z ↦ A z ⊗[ℂ] B z))) := by
          apply isQuotientMap_quotient_mk'.continuous_iff.mpr
          exact hc
        apply (hquot.comp H.continuous).congr
        intro z
        exact congrArg (fun w : TotalSpace Unit T ↦ (⟨w.proj, c w.proj w.snd⟩ :
          TotalSpace Unit (fun z : Z ↦ A z ⊗[ℂ] B z))) (H.symm_apply_apply z) }
  exact ⟨a.toIso (fun z ↦ (c z).bijective), formula⟩

omit [CompactSpace G] in
private theorem associated_cutoff_square {T : Type*} [TopologicalSpace T]
    [MulAction G T] [ContinuousSMul G T]
    (hP : IsPrincipalBundle G projection)
    (a : EquivariantSupportBundleTriple G T) (ρ : C(T, unitInterval))
    (r : C(AssociatedBundle G P T, unitInterval))
    (hr : ∀ p x, r (associatedBundleMk G P T p x) = ρ x) (p : P) (x : T)
    (mE : a.1.source.Fiber x ≃ₗ[ℂ]
      (smallBundle (AssociatedEquivariantFiber hP a.2.sourceAction)).Fiber
        (associatedBundleMk G P T p x))
    (mF : a.1.target.Fiber x ≃ₗ[ℂ]
      (smallBundle (AssociatedEquivariantFiber hP a.2.targetAction)).Fiber
        (associatedBundleMk G P T p x))
    (hmE : ∀ u, mE u =
      (smallBundleIso (AssociatedEquivariantFiber hP a.2.sourceAction)).linearEquiv _
        (associatedEquivariantFiberMk hP a.2.sourceAction p x rfl u))
    (hmF : ∀ v, mF v =
      (smallBundleIso (AssociatedEquivariantFiber hP a.2.targetAction)).linearEquiv _
        (associatedEquivariantFiberMk hP a.2.targetAction p x rfl v)) :
    let da := associatedSupportTriple hP a.1.datum a.2.sourceAction a.2.targetAction
      a.2.isEquivariant
    let A := da.toSupportBundleTriple
    (∀ u, mF (a.1.datum.cutoffLinearMap ρ x u) =
      A.datum.cutoffLinearMap r (associatedBundleMk G P T p x) (mE u)) ∧
    (∀ v, mE (a.1.datum.inverse.cutoffLinearMap ρ x v) =
      A.datum.inverse.cutoffLinearMap r (associatedBundleMk G P T p x) (mF v)) := by
  let da := associatedSupportTriple hP a.1.datum a.2.sourceAction a.2.targetAction
    a.2.isEquivariant
  let A := da.toSupportBundleTriple
  let z := associatedBundleMk G P T p x
  have hmem : z ∈ A.datum.control ↔ x ∈ a.1.datum.control :=
    associatedControl_mk_mem_iff a.1.datum.control a.2.isEquivariant.invariant_control p x
  change (∀ u, mF (a.1.datum.cutoffLinearMap ρ x u) = A.datum.cutoffLinearMap r z (mE u)) ∧
    (∀ v, mE (a.1.datum.inverse.cutoffLinearMap ρ x v) =
      A.datum.inverse.cutoffLinearMap r z (mF v))
  by_cases hx : x ∈ a.1.datum.control
  · have hz := hmem.mpr hx
    constructor
    · intro u
      exact (congrArg mF (a.1.datum.cutoffLinearMap_apply_of_mem ρ x hx u)).trans
        ((map_zero mF).trans (A.datum.cutoffLinearMap_apply_of_mem r z hz (mE u)).symm)
    · intro v
      exact (congrArg mE (a.1.datum.inverse.cutoffLinearMap_apply_of_mem ρ x hx v)).trans
        ((map_zero mE).trans (A.datum.inverse.cutoffLinearMap_apply_of_mem r z hz (mF v)).symm)
  · have hz : z ∉ A.datum.control := fun h ↦ hx (hmem.mp h)
    have boundary (u : a.1.source.Fiber x) :
        A.datum.boundary.linearEquiv ⟨z, hz⟩ (mE u) =
          mF (a.1.datum.boundary.linearEquiv ⟨x, hx⟩ u) := by
      have hsmall := da.toSupportBundleTriple_apply ⟨z, hz⟩
        (associatedEquivariantFiberMk hP a.2.sourceAction p x rfl u)
      have hdescend := congrArg ((smallBundleIso
        (AssociatedEquivariantFiber hP a.2.targetAction)).linearEquiv z)
          (associatedSupportBoundary_apply hP a.1.datum a.2.sourceAction a.2.targetAction
            a.2.isEquivariant p ⟨x, hx⟩ u)
      exact (congrArg (A.datum.boundary.linearEquiv ⟨z, hz⟩) (hmE u)).trans
        (hsmall.trans (hdescend.trans (hmF (a.1.datum.boundary.linearEquiv ⟨x, hx⟩ u)).symm))
    have inverse (v : a.1.target.Fiber x) :
        A.datum.inverse.boundary.linearEquiv ⟨z, hz⟩ (mF v) =
          mE (a.1.datum.inverse.boundary.linearEquiv ⟨x, hx⟩ v) := by
      let aBoundary : a.1.source.Fiber x ≃ₗ[ℂ] a.1.target.Fiber x :=
        a.1.datum.boundary.linearEquiv ⟨x, hx⟩
      let bBoundary : A.source.Fiber z ≃ₗ[ℂ] A.target.Fiber z :=
        A.datum.boundary.linearEquiv ⟨z, hz⟩
      apply bBoundary.injective
      change bBoundary (bBoundary.symm (mF v)) = bBoundary (mE (aBoundary.symm v))
      exact (bBoundary.apply_symm_apply _).trans
        (((boundary (aBoundary.symm v)).trans
          (congrArg mF (aBoundary.apply_symm_apply v))).symm)
    have hscalar : ((ρ x : ℝ) : ℂ) = ((r z : ℝ) : ℂ) := congrArg
      (fun t : unitInterval ↦ ((t : ℝ) : ℂ)) (hr p x).symm
    constructor
    · intro u
      exact (congrArg mF (a.1.datum.cutoffLinearMap_apply_of_not_mem ρ x hx u)).trans
        ((map_smul mF _ _).trans ((congrArg₂ (· • ·) hscalar (boundary u).symm).trans
          (A.datum.cutoffLinearMap_apply_of_not_mem r z hz (mE u)).symm))
    · intro v
      exact (congrArg mE (a.1.datum.inverse.cutoffLinearMap_apply_of_not_mem ρ x hx v)).trans
        ((map_smul mE _ _).trans ((congrArg₂ (· • ·) hscalar (inverse v).symm).trans
          (A.datum.inverse.cutoffLinearMap_apply_of_not_mem r z hz (mF v)).symm))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul Gᵐᵒᵖ P] in
private theorem exists_descended_cutoff
    {T : Type*} [TopologicalSpace T] [MulAction G T]
    (ρ : C(T, unitInterval)) (hρ : ∀ (g : G) (x : T), ρ (g • x) = ρ x)
    (U L : Set T) (hU : IsOpen U)
    (hUinv : ∀ (g : G) (x : T), g • x ∈ U ↔ x ∈ U)
    (hLinv : ∀ (g : G) (x : T), g • x ∈ L ↔ x ∈ L)
    (hzero : ∀ x ∈ U, ρ x = 0) (hone : ∀ x ∉ L, ρ x = 1) :
    ∃ r : C(AssociatedBundle G P T, unitInterval),
      (∀ p x, r (associatedBundleMk G P T p x) = ρ x) ∧
      IsOpen (associatedControl G P T U) ∧
      (∀ z ∈ associatedControl G P T U, r z = 0) ∧
      ∀ z ∉ associatedControl G P T L, r z = 1 := by
  let r : C(AssociatedBundle G P T, unitInterval) :=
    { toFun := Quotient.lift (fun z : P × T ↦ ρ z.2) (by
        rintro x y ⟨g, rfl⟩
        exact (hρ g⁻¹ x.2).symm)
      continuous_toFun := continuous_quot_lift _ (ρ.continuous.comp continuous_snd) }
  have hopen : IsOpen (associatedControl G P T U) := by
    apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    have hpre : (@Quotient.mk' (P × T) (associatedBundleSetoid G P T)) ⁻¹'
        associatedControl G P T U = Set.univ ×ˢ U := by
      ext px
      exact associatedControl_mk_mem_iff U hUinv px.1 px.2 |>.trans
        (and_iff_right (Set.mem_univ px.1)).symm
    rw [hpre]
    exact isOpen_univ.prod hU
  refine ⟨r, fun _ _ ↦ rfl, hopen, ?_, ?_⟩
  · intro z hz
    induction z using Quotient.inductionOn with
    | h px => exact hzero px.2 ((associatedControl_mk_mem_iff U hUinv px.1 px.2).mp hz)
  · intro z hz
    induction z using Quotient.inductionOn with
    | h px => exact hone px.2 (fun hx ↦ hz
        ((associatedControl_mk_mem_iff L hLinv px.1 px.2).mpr hx))

-- Bundle, cutoff and boundary comparisons retain the original base universes.
omit [CompactSpace G] [CompactSpace B] [T2Space B]
  [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y] in
private theorem exists_associated_pair_comparison (hP : IsPrincipalBundle G projection)
    (J : FiniteBundle X) (K : FiniteBundle Y)
    (action : EquivariantStructure G J.Fiber) (τ : EquivariantStructure G K.Fiber) :
    let q := associatedBundleProdMap G P X Y
    let A := smallBundle (AssociatedEquivariantFiber hP action)
    let B := smallBundle (AssociatedEquivariantFiber hP τ)
    let S := (action.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
      (τ.pullback ContinuousMap.snd (fun _ _ ↦ rfl))
    ∃ e : Iso (AssociatedEquivariantFiber hP S)
        (((A.pullback ContinuousMap.fst).tensor (B.pullback ContinuousMap.snd)).pullback q).Fiber,
      ∀ (p : P) (x : X) (y : Y) {z : AssociatedBundle G P (X × Y)}
        (hz : associatedBundleMk G P (X × Y) p (x, y) = z)
        (u : J.Fiber x) (v : K.Fiber y),
        e.linearEquiv z (associatedEquivariantFiberMk hP S p (x, y) hz (u ⊗ₜ[ℂ] v)) =
          (smallBundleIso (AssociatedEquivariantFiber hP action)).linearEquiv (q z).1
            (associatedEquivariantFiberMk hP action p x (congrArg (fun z ↦ (q z).1) hz) u) ⊗ₜ[ℂ]
          (smallBundleIso (AssociatedEquivariantFiber hP τ)).linearEquiv (q z).2
            (associatedEquivariantFiberMk hP τ p y (congrArg (fun z ↦ (q z).2) hz) v) := by
  let q := associatedBundleProdMap G P X Y
  let A := smallBundle (AssociatedEquivariantFiber hP action)
  let B := smallBundle (AssociatedEquivariantFiber hP τ)
  let σf := action.pullback (ContinuousMap.fst : C(X × Y, X)) (fun _ _ ↦ rfl)
  let τs := τ.pullback (ContinuousMap.snd : C(X × Y, Y)) (fun _ _ ↦ rfl)
  let qx := associatedBundleMap (G := G) (P := P) (ContinuousMap.fst : C(X × Y, X))
    (fun _ _ ↦ rfl)
  let qy := associatedBundleMap (G := G) (P := P) (ContinuousMap.snd : C(X × Y, Y))
    (fun _ _ ↦ rfl)
  obtain ⟨c, hc⟩ := exists_associatedEquivariantFiber_tensor_iso hP
    (J.pullback ContinuousMap.fst) (K.pullback ContinuousMap.snd) σf τs
  obtain ⟨l, hl⟩ := exists_associatedEquivariantFiber_pullback_iso hP
    (ContinuousMap.fst : C(X × Y, X)) (fun _ _ ↦ rfl) J.Fiber action
  obtain ⟨r, hr⟩ := exists_associatedEquivariantFiber_pullback_iso hP
    (ContinuousMap.snd : C(X × Y, Y)) (fun _ _ ↦ rfl) K.Fiber τ
  let l' := (l.trans ((smallBundleIso (AssociatedEquivariantFiber hP action)).pullback qx)).trans
    (pullbackCompIso (E := A.Fiber) ContinuousMap.fst q).symm
  let r' := (r.trans ((smallBundleIso (AssociatedEquivariantFiber hP τ)).pullback qy)).trans
    (pullbackCompIso (E := B.Fiber) ContinuousMap.snd q).symm
  let e := (c.trans (l'.tensor r')).trans
    (pullbackTensorIso (E := (A.pullback ContinuousMap.fst).Fiber)
      (F := (B.pullback ContinuousMap.snd).Fiber) q).symm
  refine ⟨e, ?_⟩
  intro p x y z hz u v
  change TensorProduct.congr (l'.linearEquiv z) (r'.linearEquiv z)
    (c.linearEquiv z (associatedEquivariantFiberMk hP (σf.tensor τs) p (x,y) hz
      (u ⊗ₜ[ℂ] v))) = _
  refine (congrArg (TensorProduct.congr (l'.linearEquiv z) (r'.linearEquiv z))
    (hc p (x, y) hz u v)).trans ((TensorProduct.congr_tmul _ _ _ _).trans ?_)
  have hl' : l'.linearEquiv z (associatedEquivariantFiberMk hP σf p (x, y) hz u) =
      (smallBundleIso (AssociatedEquivariantFiber hP action)).linearEquiv (qx z)
        (associatedEquivariantFiberMk hP action p x (congrArg qx hz) u) := by
    change ((pullbackCompIso (E := A.Fiber) ContinuousMap.fst q).linearEquiv z).symm
      ((smallBundleIso (AssociatedEquivariantFiber hP action)).linearEquiv (qx z)
        (l.linearEquiv z (associatedEquivariantFiberMk hP σf p (x, y) hz u))) = _
    apply ((pullbackCompIso (E := A.Fiber) ContinuousMap.fst q).linearEquiv z).injective
    erw [LinearEquiv.apply_symm_apply, pullbackCompIso_apply, hl]
    rfl
  have hr' : r'.linearEquiv z (associatedEquivariantFiberMk hP τs p (x, y) hz v) =
      (smallBundleIso (AssociatedEquivariantFiber hP τ)).linearEquiv (qy z)
        (associatedEquivariantFiberMk hP τ p y (congrArg qy hz) v) := by
    change ((pullbackCompIso (E := B.Fiber) ContinuousMap.snd q).linearEquiv z).symm
      ((smallBundleIso (AssociatedEquivariantFiber hP τ)).linearEquiv (qy z)
        (r.linearEquiv z (associatedEquivariantFiberMk hP τs p (x, y) hz v))) = _
    apply ((pullbackCompIso (E := B.Fiber) ContinuousMap.snd q).linearEquiv z).injective
    erw [LinearEquiv.apply_symm_apply, pullbackCompIso_apply, hr]
    rfl
  rw [hl', hr']
  rfl

private def associatedSmallFiberEquiv (hP : IsPrincipalBundle G projection)
    {T : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T]
    (J : FiniteBundle T) (action : EquivariantStructure G J.Fiber) (p : P) (x : T) :
    J.Fiber x ≃ₗ[ℂ] (smallBundle (AssociatedEquivariantFiber hP action)).Fiber
      (associatedBundleMk G P T p x) :=
  (LinearEquiv.ofBijective
    (IsLinearMap.mk' (associatedEquivariantFiberMk hP action p x rfl)
      (associatedEquivariantFiberMk_isLinear hP action p x rfl))
    (associatedEquivariantFiberMk_bijective hP action p x rfl)).trans
      ((smallBundleIso (AssociatedEquivariantFiber hP action)).linearEquiv _)

private theorem tensorMap_eq_of_tmul
    {A B C D W : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup W] [Module ℂ W]
    (l : (A ⊗[ℂ] B) →ₗ[ℂ] W) (e : W ≃ₗ[ℂ] (C ⊗[ℂ] D))
    (a : A →ₗ[ℂ] C) (b : B →ₗ[ℂ] D)
    (h : ∀ u v, e (l (u ⊗ₜ[ℂ] v)) = a u ⊗ₜ[ℂ] b v) :
    ∀ x, e (l x) = TensorProduct.map a b x := by
  have hmap : e.toLinearMap.comp l = TensorProduct.map a b := by
    apply TensorProduct.ext'
    intro u v
    exact (h u v).trans (TensorProduct.map_tmul a b u v).symm
  exact LinearMap.congr_fun hmap

omit [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y] in
omit [CompactSpace G] [CompactSpace B] [T2Space B] in
private theorem exists_associated_sum_pair_comparison (hP : IsPrincipalBundle G projection)
    (J₀ J₁ : FiniteBundle X) (K₀ K₁ : FiniteBundle Y)
    (σ₀ : EquivariantStructure G J₀.Fiber) (σ₁ : EquivariantStructure G J₁.Fiber)
    (τ₀ : EquivariantStructure G K₀.Fiber) (τ₁ : EquivariantStructure G K₁.Fiber) :
    let q := associatedBundleProdMap G P X Y
    let A₀ := smallBundle (AssociatedEquivariantFiber hP σ₀)
    let A₁ := smallBundle (AssociatedEquivariantFiber hP σ₁)
    let B₀ := smallBundle (AssociatedEquivariantFiber hP τ₀)
    let B₁ := smallBundle (AssociatedEquivariantFiber hP τ₁)
    let W₀ := (A₀.pullback ContinuousMap.fst).tensor (B₀.pullback ContinuousMap.snd)
    let W₁ := (A₁.pullback ContinuousMap.fst).tensor (B₁.pullback ContinuousMap.snd)
    let S₀ := (σ₀.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
      (τ₀.pullback ContinuousMap.snd (fun _ _ ↦ rfl))
    let S₁ := (σ₁.pullback ContinuousMap.fst (fun _ _ ↦ rfl)).tensor
      (τ₁.pullback ContinuousMap.snd (fun _ _ ↦ rfl))
    ∃ e : Iso (AssociatedEquivariantFiber hP (S₀.sum S₁)) ((W₀.sum W₁).pullback q).Fiber,
      ∀ (p : P) (x : X) (y : Y)
        (w : (J₀.Fiber x ⊗[ℂ] K₀.Fiber y) × (J₁.Fiber x ⊗[ℂ] K₁.Fiber y)),
        e.linearEquiv (associatedBundleMk G P (X × Y) p (x, y))
          (associatedEquivariantFiberMk hP (S₀.sum S₁) p (x, y) rfl w) =
        (TensorProduct.map (associatedSmallFiberEquiv hP J₀ σ₀ p x).toLinearMap
          (associatedSmallFiberEquiv hP K₀ τ₀ p y).toLinearMap w.1,
         TensorProduct.map (associatedSmallFiberEquiv hP J₁ σ₁ p x).toLinearMap
          (associatedSmallFiberEquiv hP K₁ τ₁ p y).toLinearMap w.2) := by
  intro q A₀ A₁ B₀ B₁ W₀ W₁ S₀ S₁
  obtain ⟨e₀, he₀⟩ := exists_associated_pair_comparison hP J₀ K₀ σ₀ τ₀
  obtain ⟨e₁, he₁⟩ := exists_associated_pair_comparison hP J₁ K₁ σ₁ τ₁
  obtain ⟨s, hs⟩ := exists_associatedEquivariantFiber_sum_iso hP _ _ S₀ S₁
  let e := (s.trans (e₀.sum e₁)).trans (sumPullbackIso q W₀ W₁).symm
  refine ⟨e, ?_⟩
  intro p x y w
  let z := associatedBundleMk G P (X × Y) p (x, y)
  let l := e₀.linearEquiv z
  let r := e₁.linearEquiv z
  change (l.prodCongr r) (s.linearEquiv z
    (associatedEquivariantFiberMk hP (S₀.sum S₁) p (x, y) rfl w)) = _
  refine (congrArg (l.prodCongr r) (hs p (x, y) rfl w)).trans ?_
  let m₀ := IsLinearMap.mk' (associatedEquivariantFiberMk hP S₀ p (x, y) rfl)
    (associatedEquivariantFiberMk_isLinear hP S₀ p (x, y) rfl)
  let m₁ := IsLinearMap.mk' (associatedEquivariantFiberMk hP S₁ p (x, y) rfl)
    (associatedEquivariantFiberMk_isLinear hP S₁ p (x, y) rfl)
  have hl := tensorMap_eq_of_tmul m₀ l
    (associatedSmallFiberEquiv hP J₀ σ₀ p x).toLinearMap
    (associatedSmallFiberEquiv hP K₀ τ₀ p y).toLinearMap (he₀ p x y rfl)
  have hr := tensorMap_eq_of_tmul m₁ r
    (associatedSmallFiberEquiv hP J₁ σ₁ p x).toLinearMap
    (associatedSmallFiberEquiv hP K₁ τ₁ p y).toLinearMap (he₁ p x y rfl)
  exact Prod.ext (hl w.1) (hr w.2)

private theorem compactSupportClass_eq_of_matching_boundaries {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] {E F A B : Z → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [TopologicalSpace (TotalSpace Unit F)]
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [TopologicalSpace (TotalSpace Unit B)]
    [IsFiniteRank E] [IsFiniteRank F] [IsFiniteRank A] [IsFiniteRank B]
    (a : CompactSupportTriple E F) (b : CompactSupportTriple A B) (e : Iso E A) (f : Iso F B)
    (h : a.control = b.control)
    (square : ∀ x (ha : x ∉ a.control) (hb : x ∉ b.control) (w : E x),
      f.linearEquiv x (a.boundary.linearEquiv ⟨x, ha⟩ w) =
        b.boundary.linearEquiv ⟨x, hb⟩ (e.linearEquiv x w)) :
    a.compactSupportClass = b.compactSupportClass :=
  a.compactSupportClass_eq_of_boundary_restrictions b e f b.control b.isCompact_control
    h.subset Set.Subset.rfl
    (fun x w ↦ square x.val (fun hx ↦ x.property (h.subset hx)) x.property w)

omit [CompactSpace G] [LocallyCompactSpace X] [T2Space X]
  [LocallyCompactSpace Y] [T2Space Y] in
private theorem associated_reciprocalTensorSymbol_natural
    (hP : IsPrincipalBundle G projection)
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    (ρ : C(X, I)) (τ : C(Y, I))
    (ρA : C(AssociatedBundle G P X, I)) (τB : C(AssociatedBundle G P Y, I))
    (hρA : ∀ (p : P) (x : X), ρA (associatedBundleMk G P X p x) = ρ x)
    (hτB : ∀ (p : P) (y : Y), τB (associatedBundleMk G P Y p y) = τ y)
    (p : P) (x : X) (y : Y) :
    let A := (associatedSupportTriple hP a.1.datum a.2.sourceAction a.2.targetAction
      a.2.isEquivariant).toSupportBundleTriple
    let B₀ := (associatedSupportTriple hP b.1.datum b.2.sourceAction b.2.targetAction
      b.2.isEquivariant).toSupportBundleTriple
    let a0 := associatedSmallFiberEquiv hP a.1.source a.2.sourceAction p x
    let a1 := associatedSmallFiberEquiv hP a.1.target a.2.targetAction p x
    let b0 := associatedSmallFiberEquiv hP b.1.source b.2.sourceAction p y
    let b1 := associatedSmallFiberEquiv hP b.1.target b.2.targetAction p y
    let source := (TensorProduct.map a0.toLinearMap b0.toLinearMap).prodMap
      (TensorProduct.map a1.toLinearMap b1.toLinearMap)
    let target := (TensorProduct.map a1.toLinearMap b0.toLinearMap).prodMap
      (TensorProduct.map a0.toLinearMap b1.toLinearMap)
    ∀ w, target (reciprocalTensorSymbol (a.1.datum.cutoffLinearMap ρ x)
        (a.1.datum.inverse.cutoffLinearMap ρ x) (b.1.datum.cutoffLinearMap τ y)
        (b.1.datum.inverse.cutoffLinearMap τ y) w) =
      reciprocalTensorSymbol
        (A.datum.cutoffLinearMap ρA (associatedBundleMk G P X p x))
        (A.datum.inverse.cutoffLinearMap ρA (associatedBundleMk G P X p x))
        (B₀.datum.cutoffLinearMap τB (associatedBundleMk G P Y p y))
        (B₀.datum.inverse.cutoffLinearMap τB (associatedBundleMk G P Y p y)) (source w) := by
  intro A B₀ a0 a1 b0 b1 source target w
  have haMaps := associated_cutoff_square hP a ρ ρA hρA p x a0 a1
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hbMaps := associated_cutoff_square hP b τ τB hτB p y b0 b1
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact reciprocalTensorSymbol_natural_apply
    (a.1.datum.cutoffLinearMap ρ x) (a.1.datum.inverse.cutoffLinearMap ρ x)
    (b.1.datum.cutoffLinearMap τ y) (b.1.datum.inverse.cutoffLinearMap τ y)
    (A.datum.cutoffLinearMap ρA (associatedBundleMk G P X p x))
    (A.datum.inverse.cutoffLinearMap ρA (associatedBundleMk G P X p x))
    (B₀.datum.cutoffLinearMap τB (associatedBundleMk G P Y p y))
    (B₀.datum.inverse.cutoffLinearMap τB (associatedBundleMk G P Y p y))
    a0.toLinearMap a1.toLinearMap b0.toLinearMap b1.toLinearMap
    haMaps.1 haMaps.2 hbMaps.1 hbMaps.2 w

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul Gᵐᵒᵖ P]
  [ContinuousSMul G X] [LocallyCompactSpace X] [T2Space X]
  [ContinuousSMul G Y] [LocallyCompactSpace Y] [T2Space Y] in
private theorem associatedControl_prod_eq_preimage
    (L : Set X) (M : Set Y)
    (hLinv : ∀ (g : G) (x : X), g • x ∈ L ↔ x ∈ L)
    (hMinv : ∀ (g : G) (y : Y), g • y ∈ M ↔ y ∈ M) :
    associatedControl G P (X × Y) (L ×ˢ M) = (associatedBundleProdMap G P X Y) ⁻¹'
      (associatedControl G P X L ×ˢ associatedControl G P Y M) := by
  ext z
  induction z using Quotient.inductionOn with
  | h px =>
    change associatedBundleMk G P (X × Y) px.1 px.2 ∈
      associatedControl G P (X × Y) (L ×ˢ M) ↔
      (associatedBundleMk G P X px.1 px.2.1 ∈ associatedControl G P X L ∧
        associatedBundleMk G P Y px.1 px.2.2 ∈ associatedControl G P Y M)
    rw [associatedControl_mk_mem_iff (L ×ˢ M)
      (fun g xy ↦ and_congr (hLinv g xy.1) (hMinv g xy.2)),
      associatedControl_mk_mem_iff L hLinv, associatedControl_mk_mem_iff M hMinv]
    rfl

private theorem associatedSupportKZero_externalProduct_of_cutoffs
    (hP : IsPrincipalBundle G projection)
    (a : EquivariantSupportBundleTriple G X) (b : EquivariantSupportBundleTriple G Y)
    (U L : Set X) (ρ : C(X, I)) (hU : IsOpen U) (ha : a.1.datum.control ⊆ U)
    (hUinv : ∀ (g : G) x, g • x ∈ U ↔ x ∈ U)
    (hL : IsCompact L) (hLinv : ∀ (g : G) x, g • x ∈ L ↔ x ∈ L)
    (hρinv : ∀ (g : G) x, ρ (g • x) = ρ x)
    (hρzero : ∀ x ∈ U, ρ x = 0) (hρone : ∀ x ∉ L, ρ x = 1)
    (V M : Set Y) (τ : C(Y, I)) (hV : IsOpen V) (hb : b.1.datum.control ⊆ V)
    (hVinv : ∀ (g : G) y, g • y ∈ V ↔ y ∈ V)
    (hM : IsCompact M) (hMinv : ∀ (g : G) y, g • y ∈ M ↔ y ∈ M)
    (hτinv : ∀ (g : G) y, τ (g • y) = τ y)
    (hτzero : ∀ y ∈ V, τ y = 0) (hτone : ∀ y ∉ M, τ y = 1) :
    let := associatedBundle_t2Space (Y := X) hP
    let := associatedBundle_locallyCompactSpace (Y := X) hP
    let := associatedBundle_t2Space (Y := Y) hP
    let := associatedBundle_locallyCompactSpace (Y := Y) hP
    let := associatedBundle_t2Space (Y := X × Y) hP
    let := associatedBundle_locallyCompactSpace (Y := X × Y) hP
    associatedSupportKZero hP (equivariantSupportKZeroExternalProduct a.kZeroClass b.kZeroClass) =
      compactSupportKZeroPullback (associatedBundleProdMap G P X Y)
        (associatedBundleProdMap_properties hP).1.isProperMap
        (compactSupportKZeroExternalProduct
          (associatedSupportKZero hP a.kZeroClass) (associatedSupportKZero hP b.kZeroClass)) := by
  classical
  intro _ _ _ _ _ _
  let Z := AssociatedBundle G P (X × Y)
  let q := associatedBundleProdMap G P X Y
  have hq : IsProperMap q := (associatedBundleProdMap_properties hP).1.isProperMap
  let da := associatedSupportTriple hP a.1.datum a.2.sourceAction a.2.targetAction
    a.2.isEquivariant
  let db := associatedSupportTriple hP b.1.datum b.2.sourceAction b.2.targetAction
    b.2.isEquivariant
  let A := da.toSupportBundleTriple
  let B₀ := db.toSupportBundleTriple
  let UA := associatedControl G P X U
  let VB := associatedControl G P Y V
  let LA := associatedControl G P X L
  let MB := associatedControl G P Y M
  have hLA : IsCompact LA := isCompact_associatedControl hP L hL hLinv
  have hMB : IsCompact MB := isCompact_associatedControl hP M hM hMinv
  let leftCutoff := exists_descended_cutoff (P := P) ρ hρinv U L hU hUinv hLinv hρzero hρone
  let rightCutoff := exists_descended_cutoff (P := P) τ hτinv V M hV hVinv hMinv hτzero hτone
  let ρA := leftCutoff.choose
  let τB := rightCutoff.choose
  have hρA := leftCutoff.choose_spec.1
  have hτB := rightCutoff.choose_spec.1
  have hUA := leftCutoff.choose_spec.2.1
  have hVB := rightCutoff.choose_spec.2.1
  have hρAzero := leftCutoff.choose_spec.2.2.1
  have hτBzero := rightCutoff.choose_spec.2.2.1
  have hρAone := leftCutoff.choose_spec.2.2.2
  have hτBone := rightCutoff.choose_spec.2.2.2
  have hA : A.datum.control ⊆ UA := by
    rintro z ⟨px, hpx, rfl⟩
    exact ⟨px, ⟨hpx.1, ha hpx.2⟩, rfl⟩
  have hB : B₀.datum.control ⊆ VB := by
    rintro z ⟨py, hpy, rfl⟩
    exact ⟨py, ⟨hpy.1, hb hpy.2⟩, rfl⟩
  let c := supportedEquivariantExternalProductTriple a b
    ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
    hρinv hLinv hτinv hMinv
  let dc := associatedSupportTriple hP c.1.datum c.2.sourceAction c.2.targetAction
    c.2.isEquivariant
  let d := supportedExternalProductTriple A B₀
    ρA UA hUA hA hρAzero LA hLA hρAone τB VB hVB hB hτBzero MB hMB hτBone
  have hproduct := equivariantSupportKZeroExternalProduct_class a b
    ρ U hU ha hρzero L hL hρone τ V hV hb hτzero M hM hτone
    hρinv hLinv hτinv hMinv
  have hproductClass := supportedExternalProductTriple_compactSupportClass A B₀
    ρA UA hUA hA hρAzero LA hLA hρAone τB VB hVB hB hτBzero MB hMB hτBone
  have productBoundary := supportedExternalProductTriple_boundary_apply A B₀
    ρA UA hUA hA hρAzero LA hLA hρAone τB VB hVB hB hτBzero MB hMB hτBone
  let dp := d.datum.pullback q hq
  -- The four factor isomorphisms give the even and odd bundle comparisons.
  let source := exists_associated_sum_pair_comparison hP
    a.1.source a.1.target b.1.source b.1.target
    a.2.sourceAction a.2.targetAction b.2.sourceAction b.2.targetAction
  let target := exists_associated_sum_pair_comparison hP
    a.1.target a.1.source b.1.source b.1.target
    a.2.targetAction a.2.sourceAction b.2.sourceAction b.2.targetAction
  let eSource := source.choose
  let eTarget := target.choose
  have heSource := source.choose_spec
  have heTarget := target.choose_spec
  have hcontrol : dc.control = dp.control :=
    associatedControl_prod_eq_preimage (P := P) L M hLinv hMinv
  have square (z : Z) (hz : z ∉ dc.control) (hp : z ∉ dp.control)
      (w : AssociatedEquivariantFiber hP c.2.sourceAction z) :
      eTarget.linearEquiv z (dc.boundary.linearEquiv ⟨z, hz⟩ w) =
        dp.boundary.linearEquiv ⟨z, hp⟩ (eSource.linearEquiv z w) := by
    revert hz hp w
    refine Quotient.inductionOn z ?_
    rintro ⟨p, x, y⟩ hz hp w
    let z := associatedBundleMk G P (X × Y) p (x, y)
    have mkSurjective := (associatedEquivariantFiberMk_bijective hP
      c.2.sourceAction p (x, y) (z := z) rfl).2
    revert w
    refine mkSurjective.forall.mpr ?_
    intro w₀
    have hxy : (x, y) ∉ c.1.datum.control := by
      intro h
      exact hz ((associatedControl_mk_mem_iff c.1.datum.control
        c.2.isEquivariant.invariant_control p (x, y)).mpr h)
    let a0 := associatedSmallFiberEquiv hP a.1.source a.2.sourceAction p x
    let a1 := associatedSmallFiberEquiv hP a.1.target a.2.targetAction p x
    let b0 := associatedSmallFiberEquiv hP b.1.source b.2.sourceAction p y
    let b1 := associatedSmallFiberEquiv hP b.1.target b.2.targetAction p y
    let ms := IsLinearMap.mk'
      (associatedEquivariantFiberMk hP c.2.sourceAction p (x, y) rfl)
      (associatedEquivariantFiberMk_isLinear hP c.2.sourceAction p (x, y) rfl)
    let mt := IsLinearMap.mk'
      (associatedEquivariantFiberMk hP c.2.targetAction p (x, y) rfl)
      (associatedEquivariantFiberMk_isLinear hP c.2.targetAction p (x, y) rfl)
    let ES := (TensorProduct.map a0.toLinearMap b0.toLinearMap).prodMap
      (TensorProduct.map a1.toLinearMap b1.toLinearMap)
    let ET := (TensorProduct.map a1.toLinearMap b0.toLinearMap).prodMap
      (TensorProduct.map a0.toLinearMap b1.toLinearMap)
    have hlinear := associated_reciprocalTensorSymbol_natural hP a b ρ τ ρA τB hρA hτB p x y w₀
    have hboundary := associatedSupportBoundary_apply hP c.1.datum c.2.sourceAction
      c.2.targetAction c.2.isEquivariant p ⟨(x, y), hxy⟩ w₀
    have hsvalue : eSource.linearEquiv z (ms w₀) = ES w₀ := heSource p x y w₀
    have htvalue : eTarget.linearEquiv z
      (mt (c.1.datum.boundary.linearEquiv ⟨(x, y), hxy⟩ w₀)) =
        ET (c.1.datum.boundary.linearEquiv ⟨(x, y), hxy⟩ w₀) :=
      heTarget p x y (c.1.datum.boundary.linearEquiv ⟨(x, y), hxy⟩ w₀)
    have hleft : dc.boundary.linearEquiv ⟨z, hz⟩ (ms w₀) =
        mt (c.1.datum.boundary.linearEquiv ⟨(x, y), hxy⟩ w₀) := hboundary
    let dcSymbol := reciprocalTensorSymbol (a.1.datum.cutoffLinearMap ρ x)
      (a.1.datum.inverse.cutoffLinearMap ρ x) (b.1.datum.cutoffLinearMap τ y)
      (b.1.datum.inverse.cutoffLinearMap τ y)
    have hdc : c.1.datum.boundary.linearEquiv ⟨(x, y), hxy⟩ w₀ = dcSymbol w₀ := rfl
    let qp : (d.datum.controlᶜ : Set _) := ⟨q z, hp⟩
    have hpull : dp.boundary.linearEquiv ⟨z, hp⟩ (ES w₀) =
        d.datum.boundary.linearEquiv qp (ES w₀) :=
      RelativeTriple.pullback_apply d.datum.boundary q ⟨z, hp⟩ (ES w₀)
    have hdp := productBoundary qp (ES w₀)
    let sourceBoundary := dp.boundary.linearEquiv ⟨z, hp⟩
    let targetCoordinate := eTarget.linearEquiv z
    have hSource := (congrArg sourceBoundary hsvalue).trans (hpull.trans hdp)
    have hTarget := (congrArg targetCoordinate hleft).trans
      (htvalue.trans ((congrArg ET hdc).trans hlinear))
    exact hTarget.trans hSource.symm
  have hclass := compactSupportClass_eq_of_matching_boundaries dc dp eSource eTarget hcontrol square
  let descent := associatedSupportKZero (Y := X × Y) hP
  let pull := compactSupportKZeroPullback q hq
  have hdescent : descent c.kZeroClass = dc.compactSupportClass := associatedSupportKZero_class hP c
  have hpull := d.datum.compactSupportClass_pullback q hq
  have hmodel := compactSupportTriple_compactSupportClass_ofBoundary d.source d.target d.datum
  have hleft := (congrArg descent hproduct).trans (hdescent.trans hclass)
  have hright := ((congrArg pull hmodel).trans (congrArg pull hproductClass)).trans
    (congrArg₂ (fun x y ↦ pull (compactSupportKZeroExternalProduct x y))
      (associatedSupportKZero_class hP a).symm (associatedSupportKZero_class hP b).symm)
  exact hleft.trans (hpull.trans hright)


-- Keep the exact quotient, pullback and small-model structures in the dependent boundary square.
/-- The equivariant product descends to the ordinary product restricted to the same-base locus. -/
theorem associatedSupportKZero_externalProduct (hP : IsPrincipalBundle G projection)
    (a : EquivariantSupportTripleKZero G X) (b : EquivariantSupportTripleKZero G Y) :
    letI := associatedBundle_t2Space (Y := X) hP
    letI := associatedBundle_locallyCompactSpace (Y := X) hP
    letI := associatedBundle_t2Space (Y := Y) hP
    letI := associatedBundle_locallyCompactSpace (Y := Y) hP
    letI := associatedBundle_t2Space (Y := X × Y) hP
    letI := associatedBundle_locallyCompactSpace (Y := X × Y) hP
    associatedSupportKZero hP (equivariantSupportKZeroExternalProduct a b) =
      compactSupportKZeroPullback (associatedBundleProdMap G P X Y)
        (associatedBundleProdMap_properties hP).1.isProperMap
        (compactSupportKZeroExternalProduct
          (associatedSupportKZero hP a) (associatedSupportKZero hP b)) := by
  /- Compare the native associated bundles with the ordinary product bundles over
  the same principal representative. Descend the specified invariant cutoffs,
  then check their four signed reciprocal blocks under those same isomorphisms.
  The exact compact controls agree under the proper paired map, so conjugation
  and proper pullback identify the classes. Actual triple representatives cover
  arbitrary input classes by the existing presentation's surjectivity. -/
  classical
  -- Use actual triple representatives of the two support classes.
  obtain ⟨a, rfl⟩ := equivariantSupportBundleTriple_kZeroClass_surjective a
  obtain ⟨b, rfl⟩ := equivariantSupportBundleTriple_kZeroClass_surjective b
  obtain ⟨U, hU, ha, hUinv, L, hL, _, hLinv, ρ, hρinv, hρzero, hρone⟩ :=
    exists_invariant_time_cutoff (G := G) a.1.datum.control a.1.datum.isCompact_control
  obtain ⟨V, hV, hb, hVinv, M, hM, _, hMinv, τ, hτinv, hτzero, hτone⟩ :=
    exists_invariant_time_cutoff (G := G) b.1.datum.control b.1.datum.isCompact_control
  exact associatedSupportKZero_externalProduct_of_cutoffs hP a b
    U L ρ hU ha hUinv hL hLinv hρinv hρzero hρone
    V M τ hV hb hVinv hM hMinv hτinv hτzero hτone


end AtiyahSinger
