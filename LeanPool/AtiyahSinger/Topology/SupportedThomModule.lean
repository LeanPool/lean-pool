/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.CompactSupportCoefficientRestriction
public import LeanPool.AtiyahSinger.Topology.HermitianSupportedThom
public import LeanPool.AtiyahSinger.Topology.SupportTensorAction
public import LeanPool.AtiyahSinger.Topology.ThomTensorCoefficient
public import LeanPool.AtiyahSinger.Topology.ThomNaturality

/-!
# The module formula for the supported K-theory Thom operator

Public module ID: M2216.

The same base cutoff and compact zero control are used before and after
right tensoring by an ungraded coefficient. Ordinary tensor reassociation
intertwines both original reciprocal blocks. Thus the coefficient action
commutes with the actual supported Thom map. Passing through the open
inclusion into the coefficient compactification handles compact-support
coefficients without a pullback along the nonproper bundle projection.

Sources: SG Appendix C.1; Karoubi IV.5.22(b). The comparison below retains
both the native support triples and the existing proper-graph action.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle Topology
open scoped TensorProduct unitInterval

universe u v w

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace trivialTopology isFiniteRank_trivial
  IdempotentMatrix.fiberTotalSpaceTopology IdempotentMatrix.isFiniteRank_fiber

private theorem tensorRight_boundary_map
    {X : Type (max u w)} [TopologicalSpace X]
    {A B : X → Type w}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (W : X → Type) [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]
    (a : CompactSupportTriple A B) (d : ∀ x, A x →ₗ[ℂ] B x)
    (hd : ∀ z : (a.controlᶜ : Set X), (a.boundary.linearEquiv z).toLinearMap = d z.val)
    (z : (a.controlᶜ : Set X)) :
    ∀ (v v' : A z.val ⊗[ℂ] W z.val) (_ : v = v'),
      (a.tensorRight W).boundary.linearEquiv z v =
        TensorProduct.map (d z.val) (LinearMap.id : W z.val →ₗ[ℂ] W z.val) v' := by
  intro v v' hv
  subst v'
  let e : (A z.val ⊗[ℂ] W z.val) ≃ₗ[ℂ] (B z.val ⊗[ℂ] W z.val) :=
    (a.tensorRight W).boundary.linearEquiv z
  let f := TensorProduct.map (d z.val) (LinearMap.id : W z.val →ₗ[ℂ] W z.val)
  change e v = f v
  induction v using TensorProduct.inductionOn with
  | tmul r w =>
    change TensorProduct.congr (a.boundary.linearEquiv z)
      (LinearEquiv.refl ℂ (W z.val)) (r ⊗ₜ[ℂ] w) = f (r ⊗ₜ[ℂ] w)
    have h := TensorProduct.congr_tmul (a.boundary.linearEquiv z)
      (LinearEquiv.refl ℂ (W z.val)) r w
    exact h.trans (congrArg (fun y ↦ y ⊗ₜ[ℂ] w) (LinearMap.congr_fun (hd z) r))
  | add r s hr hs =>
    exact (e.map_add r s).trans ((congrArg₂ (· + ·) hr hs).trans (f.map_add r s).symm)

private theorem tensorRight_cutoffLinearMap
    {X : Type*} [TopologicalSpace X] {A B W : X → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]
    (a : CompactSupportTriple A B) (ρ : C(X, I)) (x : X) :
    (a.tensorRight W).cutoffLinearMap ρ x =
      TensorProduct.map (a.cutoffLinearMap ρ x) (LinearMap.id : W x →ₗ[ℂ] W x) := by
  classical
  apply TensorProduct.ext'
  intro v w
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  by_cases hx : x ∈ a.control
  · rw [(a.tensorRight W).cutoffLinearMap_apply_of_mem ρ x hx,
      a.cutoffLinearMap_apply_of_mem ρ x hx, TensorProduct.zero_tmul]
  · rw [(a.tensorRight W).cutoffLinearMap_apply_of_not_mem ρ x hx,
      a.cutoffLinearMap_apply_of_not_mem ρ x hx]
    let e : A x ≃ₗ[ℂ] B x := a.boundary.linearEquiv ⟨x, hx⟩
    let c : ℂ := ρ x
    change c • (TensorProduct.congr e (LinearEquiv.refl ℂ (W x)) (v ⊗ₜ[ℂ] w)) =
      (c • e v) ⊗ₜ[ℂ] w
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.smul_tmul']

private theorem exists_pullback_tensor_coefficient_iso {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A A' : X → Type*} {W : Y → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (A' x)] [∀ x, Module ℂ (A' x)]
    [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit A')]
    [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]
    (f : C(X, Y)) (p : C(Z, X))
    (e : Iso A' (fun x ↦ A x ⊗[ℂ] (f *ᵖ W) x)) :
    ∃ u : Iso (p *ᵖ A') (fun z ↦ (p *ᵖ A) z ⊗[ℂ] ((f.comp p) *ᵖ W) z),
      ∀ (z : Z) (w : A' (p z)), u.linearEquiv z w = e.linearEquiv (p z) w := by
  let u : Iso (p *ᵖ A') (fun z ↦ (p *ᵖ A) z ⊗[ℂ] ((f.comp p) *ᵖ W) z) :=
    (e.pullback p).trans ((pullbackTensorIso p).trans
      ((Iso.refl (p *ᵖ A)).tensor (pullbackCompIso (E := W) f p)))
  refine ⟨u, ?_⟩
  intro z w
  have hr : (pullbackCompIso (E := W) f p).linearEquiv z =
      LinearEquiv.refl ℂ (W (f (p z))) := LinearEquiv.ext (pullbackCompIso_apply f p z)
  change TensorProduct.congr (LinearEquiv.refl ℂ (A (p z)))
    ((pullbackCompIso (E := W) f p).linearEquiv z) (e.linearEquiv (p z) w) = _
  rw [hr]
  erw [TensorProduct.congr_refl_refl]
  rfl

private theorem thomTensorSymbol_tensorRight_apply_of_maps_eq
    {A B W V : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d : A →ₗ[ℂ] B) (d' : B →ₗ[ℂ] A) (z : V)
    (e : (A ⊗[ℂ] W) →ₗ[ℂ] (B ⊗[ℂ] W)) (e' : (B ⊗[ℂ] W) →ₗ[ℂ] (A ⊗[ℂ] W))
    (he : e = TensorProduct.map d LinearMap.id) (he' : e' = TensorProduct.map d' LinearMap.id)
    (u : (((A ⊗[ℂ] W) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0) ×
      ((B ⊗[ℂ] W) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 1)) ≃ₗ[ℂ]
      (((A ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0) ×
        (B ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 1)) ⊗[ℂ] W))
    (v : (((B ⊗[ℂ] W) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0) ×
      ((A ⊗[ℂ] W) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 1)) ≃ₗ[ℂ]
      (((B ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 0) ×
        (A ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) 1)) ⊗[ℂ] W))
    (hu₀ : ∀ a w p, u ((a ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] p, 0) = (a ⊗ₜ[ℂ] p, 0) ⊗ₜ[ℂ] w)
    (hu₁ : ∀ b w q, u (0, (b ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] q) = (0, b ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] w)
    (hv₀ : ∀ b w p, v ((b ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] p, 0) = (b ⊗ₜ[ℂ] p, 0) ⊗ₜ[ℂ] w)
    (hv₁ : ∀ a w q, v (0, (a ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] q) = (0, a ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] w) :
    ∀ w, v (thomTensorSymbol e e' z w) =
      TensorProduct.map (thomTensorSymbol d d' z) (LinearMap.id : W →ₗ[ℂ] W) (u w) := by
  subst e
  subst e'
  intro w
  exact LinearMap.congr_fun (thomTensorSymbol_tensorRight d d' z u v hu₀ hu₁ hv₀ hv₁) w

private theorem thomTensorSymbol_tensorRight_cutoff_apply
    {X : Type*} [TopologicalSpace X] {A B W E : X → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]
    (a : CompactSupportTriple A B) (ρ : C(X, I)) (x : X) (z : E x)
    (u : (((A x ⊗[ℂ] W x) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      ((B x ⊗[ℂ] W x) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)) ≃ₗ[ℂ]
      (((A x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
        (B x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)) ⊗[ℂ] W x))
    (v : (((B x ⊗[ℂ] W x) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
      ((A x ⊗[ℂ] W x) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)) ≃ₗ[ℂ]
      (((B x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0) ×
        (A x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1)) ⊗[ℂ] W x))
    (hu₀ : ∀ b w p, u ((b ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] p, 0) = (b ⊗ₜ[ℂ] p, 0) ⊗ₜ[ℂ] w)
    (hu₁ : ∀ b w q, u (0, (b ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] q) = (0, b ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] w)
    (hv₀ : ∀ b w p, v ((b ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] p, 0) = (b ⊗ₜ[ℂ] p, 0) ⊗ₜ[ℂ] w)
    (hv₁ : ∀ b w q, v (0, (b ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] q) = (0, b ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] w) :
    ∀ w, v (thomTensorSymbol ((a.tensorRight W).cutoffLinearMap ρ x)
        ((a.inverse.tensorRight W).cutoffLinearMap ρ x) z w) =
      TensorProduct.map (thomTensorSymbol (a.cutoffLinearMap ρ x) (a.inverse.cutoffLinearMap ρ x) z)
        (LinearMap.id : W x →ₗ[ℂ] W x) (u w) := by
  exact thomTensorSymbol_tensorRight_apply_of_maps_eq
    (a.cutoffLinearMap ρ x) (a.inverse.cutoffLinearMap ρ x) z
    ((a.tensorRight W).cutoffLinearMap ρ x) ((a.inverse.tensorRight W).cutoffLinearMap ρ x)
    (tensorRight_cutoffLinearMap a ρ x) (tensorRight_cutoffLinearMap a.inverse ρ x)
    u v hu₀ hu₁ hv₀ hv₁

private theorem compactSupportClass_eq_tensorRight_of_boundary
    {Z : Type (max u w)} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    {A B A' B' : Z → Type w} {W : Z → Type}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (B' z)] [∀ z, Module ℂ (B' z)]
    [∀ z, AddCommGroup (W z)] [∀ z, Module ℂ (W z)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [TopologicalSpace (TotalSpace Unit A')] [IsFiniteRank A']
    [TopologicalSpace (TotalSpace Unit B')] [IsFiniteRank B']
    [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]
    (a : CompactSupportTriple A B) (b : CompactSupportTriple A' B')
    (u : Iso A' (fun z ↦ A z ⊗[ℂ] W z)) (v : Iso B' (fun z ↦ B z ⊗[ℂ] W z))
    (hcontrol : a.control ⊆ b.control)
    (d : ∀ z, A z →ₗ[ℂ] B z) (d' : ∀ z, A' z →ₗ[ℂ] B' z)
    (hd : ∀ z : (a.controlᶜ : Set Z), (a.boundary.linearEquiv z).toLinearMap = d z.val)
    (hd' : ∀ z : (b.controlᶜ : Set Z), (b.boundary.linearEquiv z).toLinearMap = d' z.val)
    (u₀ : ∀ z, A' z ≃ₗ[ℂ] (A z ⊗[ℂ] W z)) (v₀ : ∀ z, B' z ≃ₗ[ℂ] (B z ⊗[ℂ] W z))
    (hu : ∀ z w, u.linearEquiv z w = u₀ z w)
    (hv : ∀ z w, v.linearEquiv z w = v₀ z w)
    (hcomm : ∀ z w, v₀ z (d' z w) = TensorProduct.map (d z) LinearMap.id (u₀ z w)) :
    b.compactSupportClass = (a.tensorRight W).compactSupportClass := by
  apply b.compactSupportClass_eq_of_boundary_restrictions (a.tensorRight W) u v
    b.control b.isCompact_control Set.Subset.rfl hcontrol
  intro z w
  let y : (a.controlᶜ : Set Z) := ⟨z.val, fun hx ↦ z.property (hcontrol hx)⟩
  let m := TensorProduct.map (d z.val) (LinearMap.id : W z.val →ₗ[ℂ] W z.val)
  have hleft := (hv z.val (b.boundary.linearEquiv z w)).trans
    (congrArg (fun w' ↦ v₀ z.val w') (LinearMap.congr_fun (hd' z) w))
  have hright := (tensorRight_boundary_map W a d hd y _ _ rfl).trans
    (congrArg (fun w' ↦ m w') (hu z.val w))
  exact hleft.trans ((hcomm z.val w).trans hright.symm)

private theorem supportedThomTriple_finite_coefficient
    {X : Type u} {B : Type v} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace B]
    {E : X → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h : ContinuousHermitianMetric E) (f : C(X, B)) (s : SupportBundleTriple X)
    (W : FiniteBundle B) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
    (hcontrol : s.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
    (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1) :
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (h.toCore x).toCore
    let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
    let Wp := W.pullback f
    let t := SupportBundleTriple.ofBoundary (s.source.tensor Wp) (s.target.tensor Wp)
      (s.datum.tensorRight Wp.Fiber)
    let evenPart : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
    let oddPart : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
    let S := fun x : X ↦ (s.source.Fiber x ⊗[ℂ] evenPart x) ×
      (s.target.Fiber x ⊗[ℂ] oddPart x)
    let T := fun x : X ↦ (s.target.Fiber x ⊗[ℂ] evenPart x) ×
      (s.source.Fiber x ⊗[ℂ] oddPart x)
    let sa : CompactSupportTriple (p *ᵖ S) (p *ᵖ T) :=
      supportedThomTriple E h.continuous_pairing s ρ U hU hcontrol hzero L hL hone
    let S' := fun x : X ↦ (t.source.Fiber x ⊗[ℂ] evenPart x) ×
      (t.target.Fiber x ⊗[ℂ] oddPart x)
    let T' := fun x : X ↦ (t.target.Fiber x ⊗[ℂ] evenPart x) ×
      (t.source.Fiber x ⊗[ℂ] oddPart x)
    let ta : CompactSupportTriple (p *ᵖ S') (p *ᵖ T') :=
      supportedThomTriple E h.continuous_pairing t ρ U hU hcontrol hzero L hL hone
    ta.compactSupportClass = (sa.tensorRight ((f.comp p) *ᵖ W.Fiber)).compactSupportClass := by
  classical
  intro p Wp t evenPart oddPart S T sa S' T' ta
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (h.toCore x).toCore
  let := isFiniteRank_pullback (E := S) p
  let := isFiniteRank_pullback (E := T) p
  let := isFiniteRank_pullback (E := S') p
  let := isFiniteRank_pullback (E := T') p
  let := isFiniteRank_pullback (E := W.Fiber) (f.comp p)
  let dsource (z : TotalSpace Unit E) : S z.proj →ₗ[ℂ] T z.proj :=
    thomTensorSymbol (s.datum.cutoffLinearMap ρ z.proj)
      (s.datum.inverse.cutoffLinearMap ρ z.proj) z.snd
  let dtarget (z : TotalSpace Unit E) : S' z.proj →ₗ[ℂ] T' z.proj :=
    thomTensorSymbol (t.datum.cutoffLinearMap ρ z.proj)
      (t.datum.inverse.cutoffLinearMap ρ z.proj) z.snd
  have hta (z : (ta.controlᶜ : Set (TotalSpace Unit E))) :
      (ta.boundary.linearEquiv z).toLinearMap = dtarget z.val :=
    supportedThomTriple_boundary_toLinearMap E h.continuous_pairing t ρ U hU hcontrol hzero
      L hL hone z
  have hsa (z : (sa.controlᶜ : Set (TotalSpace Unit E))) :
      (sa.boundary.linearEquiv z).toLinearMap = dsource z.val :=
    supportedThomTriple_boundary_toLinearMap E h.continuous_pairing s ρ U hU hcontrol hzero
      L hL hone z
  -- The actual coefficient is moved through the two exterior parity factors with no sign.
  let sourceComparison := exists_thomTensorCoefficient_iso
    s.source.Fiber s.target.Fiber evenPart oddPart Wp.Fiber
  let targetComparison := exists_thomTensorCoefficient_iso
    s.target.Fiber s.source.Fiber evenPart oddPart Wp.Fiber
  let u₀ := sourceComparison.choose
  let v₀ := targetComparison.choose
  have hu₀ := sourceComparison.choose_spec.1
  have hu₁ := sourceComparison.choose_spec.2
  have hv₀ := targetComparison.choose_spec.1
  have hv₁ := targetComparison.choose_spec.2
  have symbol_apply (x : X) (z : E x) :=
    thomTensorSymbol_tensorRight_cutoff_apply (W := Wp.Fiber) s.datum ρ x z
      (u₀.linearEquiv x) (v₀.linearEquiv x) (hu₀ x) (hu₁ x) (hv₀ x) (hv₁ x)
  let sourceLift := exists_pullback_tensor_coefficient_iso (W := W.Fiber) f p u₀
  let targetLift := exists_pullback_tensor_coefficient_iso (W := W.Fiber) f p v₀
  let u := sourceLift.choose
  let v := targetLift.choose
  have humap := sourceLift.choose_spec
  have hvmap := targetLift.choose_spec
  let coefficient := (f.comp p) *ᵖ W.Fiber
  let compare := compactSupportClass_eq_tensorRight_of_boundary
    (Z := TotalSpace Unit E) (A := p *ᵖ S) (B := p *ᵖ T)
    (A' := p *ᵖ S') (B' := p *ᵖ T') (W := coefficient)
  let uPoint (z : TotalSpace Unit E) : (p *ᵖ S') z ≃ₗ[ℂ] ((p *ᵖ S) z ⊗[ℂ] coefficient z) :=
    u₀.linearEquiv z.proj
  let vPoint (z : TotalSpace Unit E) : (p *ᵖ T') z ≃ₗ[ℂ] ((p *ᵖ T) z ⊗[ℂ] coefficient z) :=
    v₀.linearEquiv z.proj
  have hcomm (z : TotalSpace Unit E) (w : (p *ᵖ S') z) :
      vPoint z (dtarget z w) =
        TensorProduct.map (dsource z) (LinearMap.id : coefficient z →ₗ[ℂ] coefficient z)
          (uPoint z w) := by
    apply symbol_apply z.proj z.snd w
  have hcontrol' : sa.control ⊆ ta.control := Set.Subset.rfl
  exact compare sa ta u v hcontrol' dsource dtarget hsa hta uPoint vPoint humap hvmap hcomm


private theorem supportedThomHom_finite_coefficient
    {X : Type u} {B : Type v} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {E : X → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h : ContinuousHermitianMetric E) (f : C(X, B)) (s : SupportBundleTriple X)
    (W : FiniteBundle B) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
    (hcontrol : s.datum.control ⊆ U) (hzero : ∀ x ∈ U, ρ x = 0)
    (L : Set X) (hL : IsCompact L) (hone : ∀ x ∉ L, ρ x = 1) :
    h.supportedThomHom (complexKZeroCompactSupportAction f W.kZeroClass s.compactSupportClass) =
      complexKZeroCompactSupportAction (f.comp ⟨π Unit E, continuous_proj⟩) W.kZeroClass
        (h.supportedThomHom s.compactSupportClass) := by
  classical
  -- Install the given metric without changing the original complex module structure.
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (h.toCore x).toCore
  let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  let Wp := W.pullback f
  let t := SupportBundleTriple.ofBoundary (s.source.tensor Wp) (s.target.tensor Wp)
    (s.datum.tensorRight Wp.Fiber)
  have hs : s.datum.compactSupportClass = s.compactSupportClass :=
    compactSupportTriple_compactSupportClass_ofBoundary s.source s.target s.datum
  have hinput : t.compactSupportClass =
      complexKZeroCompactSupportAction f W.kZeroClass s.compactSupportClass := by
    rw [← compactSupportTriple_compactSupportClass_ofBoundary]
    rw [CompactSupportTriple.compactSupportClass_tensorRight_pullback, hs]
    rfl
  let evenPart : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
  let oddPart : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
  let S := fun x : X ↦ (s.source.Fiber x ⊗[ℂ] evenPart x) ×
    (s.target.Fiber x ⊗[ℂ] oddPart x)
  let T := fun x : X ↦ (s.target.Fiber x ⊗[ℂ] evenPart x) ×
    (s.source.Fiber x ⊗[ℂ] oddPart x)
  let S' := fun x : X ↦ ((s.source.Fiber x ⊗[ℂ] Wp.Fiber x) ⊗[ℂ] evenPart x) ×
    ((s.target.Fiber x ⊗[ℂ] Wp.Fiber x) ⊗[ℂ] oddPart x)
  let T' := fun x : X ↦ ((s.target.Fiber x ⊗[ℂ] Wp.Fiber x) ⊗[ℂ] evenPart x) ×
    ((s.source.Fiber x ⊗[ℂ] Wp.Fiber x) ⊗[ℂ] oddPart x)
  let sa : CompactSupportTriple (p *ᵖ S) (p *ᵖ T) :=
    supportedThomTriple E h.continuous_pairing s ρ U hU hcontrol hzero L hL hone
  let ta : CompactSupportTriple (p *ᵖ S') (p *ᵖ T') :=
    supportedThomTriple E h.continuous_pairing t ρ U hU hcontrol hzero L hL hone
  let tc := sa.tensorRight ((f.comp p) *ᵖ W.Fiber)
  have hsThom : h.supportedThomHom s.compactSupportClass = sa.compactSupportClass :=
    supportedThomHom_class E h.continuous_pairing s ρ U hU hcontrol hzero L hL hone
  have htThom : h.supportedThomHom t.compactSupportClass = ta.compactSupportClass :=
    supportedThomHom_class E h.continuous_pairing t ρ U hU hcontrol hzero L hL hone
  have hcThom : tc.compactSupportClass =
      complexKZeroCompactSupportAction (f.comp p) W.kZeroClass sa.compactSupportClass :=
    sa.compactSupportClass_tensorRight_pullback W.Fiber (f.comp p)
  have hclass : ta.compactSupportClass = tc.compactSupportClass :=
    supportedThomTriple_finite_coefficient h f s W ρ U hU hcontrol hzero L hL hone
  exact (congrArg h.supportedThomHom hinput.symm).trans
    (htThom.trans (hclass.trans (hcThom.trans
      (congrArg (complexKZeroCompactSupportAction (f.comp p) W.kZeroClass) hsThom.symm))))

-- Normalize the reciprocal Thom blocks and their common right tensor coefficient.
/-- The supported Thom operator commutes with coefficients from a compact base. -/
theorem supportedThomHom_complexKZeroCompactSupportAction
    {X : Type u} {B : Type v} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {E : X → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h : ContinuousHermitianMetric E) (f : C(X, B))
    (b : ComplexKZero B) (a : CompactSupportKZero X) :
    h.supportedThomHom (complexKZeroCompactSupportAction f b a) =
      complexKZeroCompactSupportAction
        (f.comp ⟨π Unit E, continuous_proj⟩) b (h.supportedThomHom a) := by
  classical
  obtain ⟨s, rfl⟩ := supportBundleTriple_compactSupportClass_surjective a
  -- Fix one support representative and one cutoff for every coefficient bundle.
  obtain ⟨U, hU, hcontrol, L, hL, _hUL, ρ, hzero, hone⟩ :=
    exists_time_cutoff s.datum.control s.datum.isCompact_control
  have positive (W : FiniteBundle B) :=
    supportedThomHom_finite_coefficient h f s W ρ U hU hcontrol hzero L hL hone
  -- Arbitrary compact coefficients are differences of actual finite bundle classes.
  obtain ⟨q, n, hq⟩ := exists_class_sub_trivial b
  let W := smallBundle (fun x ↦ q.fiber x)
  have hW : W.kZeroClass = kZeroClass (fun x ↦ q.fiber x) :=
    (kZeroClass_eq_of_iso (smallBundleIso (fun x ↦ q.fiber x))).symm
  rw [← hW] at hq
  rw [hq]
  simp only [map_sub, AddMonoidHom.sub_apply]
  exact congrArg₂ (· - ·) (positive W) (positive (FiniteBundle.trivial B n))

-- Human-verified.
-- - Naturality, direct sums, and the zero section for the Thom construction. The review covers the
--   theorem statement and its documented mathematical correspondence.
/-- The supported Thom operator commutes with the original compact-support graph action. -/
theorem supportedThomHom_action
    {X : Type u} {Y : Type v} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {E : X → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h : ContinuousHermitianMetric E) (f : C(X, Y))
    (b : CompactSupportKZero Y) (a : CompactSupportKZero X) :
    h.supportedThomHom (compactSupportKZeroAction f b a) =
      compactSupportKZeroAction (f.comp ⟨π Unit E, continuous_proj⟩) b
        (h.supportedThomHom a) := by
  let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  let j : C(Y, OnePoint Y) := ⟨OnePoint.some, OnePoint.continuous_coe⟩
  have hj : IsOpenEmbedding j := OnePoint.isOpenEmbedding_coe
  let c := compactSupportKZeroOpenPushforward j hj b
  let e := compactSupportKZeroCompactEquiv (OnePoint Y)
  -- Extend this same coefficient into its compactification and use the compact-base formula.
  have hc := h.supportedThomHom_complexKZeroCompactSupportAction (j.comp f) (e c) a
  change h.supportedThomHom (compactSupportKZeroAction (j.comp f) (e.symm (e c)) a) =
    compactSupportKZeroAction ((j.comp f).comp p) (e.symm (e c))
      (h.supportedThomHom a) at hc
  rw [e.symm_apply_apply] at hc
  -- The coefficient-collapse square returns the original graph action on both total spaces.
  have hcomp : (j.comp f).comp p = j.comp (f.comp p) := rfl
  rw [hcomp, compactSupportKZeroAction_openPushforward_coefficient,
    compactSupportKZeroAction_openPushforward_coefficient] at hc
  exact hc

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
