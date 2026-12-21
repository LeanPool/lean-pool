/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.BundleTotalPullback
public import LeanPool.AtiyahSinger.Topology.ExteriorBundle
public import LeanPool.AtiyahSinger.Topology.SupportTensorAction

/-!
# Exterior and tensor bundle pullbacks for the Thom symbol

The comparison isomorphisms carry each vector to the corresponding vector over
the same base point. Continuity uses the exterior, tensor, sum, and pullback
topologies of the original bundles.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

section FiberMaps

open Bundle

variable {Z : Type*}
  {A : Z → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
  [TopologicalSpace (TotalSpace Unit A)]
  {B : Z → Type*} [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
  [TopologicalSpace (TotalSpace Unit B)]
  {C : Z → Type*} [∀ z, AddCommGroup (C z)] [∀ z, Module ℂ (C z)]
  [TopologicalSpace (TotalSpace Unit C)]

/-- A composition of bundle isomorphisms applies the two specified maps on each fiber. -/
theorem Iso.trans_linearEquiv_apply (e : Iso A B) (f : Iso B C) (z : Z) (w : A z) :
    (e.trans f).linearEquiv z w = f.linearEquiv z (e.linearEquiv z w) := rfl

private theorem iso_trans_value_of_values (e : Iso A B) (f : Iso B C) (z : Z)
    (a : A z) (b : B z) (c : C z) (he : e.linearEquiv z a = b)
    (hf : f.linearEquiv z b = c) :
    (e.trans f).linearEquiv z a = c :=
  (Iso.trans_linearEquiv_apply e f z a).trans ((congrArg (f.linearEquiv z) he).trans hf)

end FiberMaps

section PullbackFunctor

open Bundle
open scoped TensorProduct

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (E : Y → Type*) [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]

omit [IsFiniteRank E] in
private theorem continuous_exteriorPullbackLift (f : C(X, Y)) :
    Continuous (fun z : TotalSpace Unit (fun x : X ↦ ExteriorAlgebra ℂ ((f *ᵖ E) x)) ↦
      (⟨f z.proj, z.snd⟩ : TotalSpace Unit (fun y ↦ ExteriorAlgebra ℂ (E y)))) := by
  let W := fun y ↦ ExteriorAlgebra ℂ (E y)
  let V := fun x ↦ ExteriorAlgebra ℂ ((f *ᵖ E) x)
  apply continuous_iSup_dom.mpr
  intro m
  apply continuous_iSup_dom.mpr
  intro k
  apply continuous_coinduced_dom.mpr
  let D := TotalSpace Unit (fun x : X ↦
    (Fin m → ℂ) × (∀ j : Fin m, Fin (k j) → (f *ᵖ E) x))
  let D' := TotalSpace Unit (fun y : Y ↦
    (Fin m → ℂ) × (∀ j : Fin m, Fin (k j) → E y))
  let : TopologicalSpace D := TopologicalSpace.induced
    (fun z : D ↦ (z.proj, z.snd.1,
      fun j l ↦ (⟨z.proj, z.snd.2 j l⟩ : TotalSpace Unit (f *ᵖ E)))) inferInstance
  let : TopologicalSpace D' := TopologicalSpace.induced
    (fun z : D' ↦ (z.proj, z.snd.1,
      fun j l ↦ (⟨z.proj, z.snd.2 j l⟩ : TotalSpace Unit E))) inferInstance
  have hd : Continuous (fun z : D ↦ (z.proj, z.snd.1,
      fun j l ↦ (⟨z.proj, z.snd.2 j l⟩ : TotalSpace Unit (f *ᵖ E)))) :=
    continuous_induced_dom
  have htuple : Continuous (fun z : D ↦ (⟨f z.proj, z.snd⟩ : D')) := by
    apply continuous_induced_rng.mpr
    exact (f.continuous.comp hd.fst).prodMk (hd.snd.fst.prodMk
      (continuous_pi fun j ↦ continuous_pi fun l ↦
        (Pullback.continuous_lift Unit E f).comp
          ((continuous_apply l).comp ((continuous_apply j).comp hd.snd.snd))))
  have hwedge : Continuous (fun z : D' ↦ (⟨z.proj,
      ∑ j : Fin m, z.snd.1 j • ExteriorAlgebra.ιMulti ℂ (k j) (z.snd.2 j)⟩ :
        TotalSpace Unit W)) :=
    continuous_iSup_rng (i := m) (continuous_iSup_rng (i := k) continuous_coinduced_rng)
  exact hwedge.comp htuple

private def exteriorParityPullbackIso (f : C(X, Y)) (i : ZMod 2) :
    @Iso X (fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i)
      (f *ᵖ fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i) _ _ _ _
      (exteriorParityTopology (E := f *ᵖ E) i)
      (Pullback.TotalSpace.topologicalSpace Unit
        (fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i) f) := by
  let W := fun y ↦ ExteriorAlgebra ℂ (E y)
  let V := fun x ↦ ExteriorAlgebra ℂ ((f *ᵖ E) x)
  have hlift := continuous_exteriorPullbackLift E f
  let P : Y → Type _ := fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i
  let Q : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i
  let : IsFiniteRank (f *ᵖ E) := isFiniteRank_pullback (E := E) f
  let : IsFiniteRank Q := isFiniteRank_exteriorParity (E := f *ᵖ E) i
  let : IsFiniteRank (f *ᵖ P) := isFiniteRank_pullback (E := P) f
  have hparity : Continuous (fun z : TotalSpace Unit Q ↦
      (⟨f z.proj, z.snd⟩ : TotalSpace Unit P)) := by
    apply continuous_induced_rng.mpr
    have hinc : Continuous (fun z : TotalSpace Unit Q ↦
        (⟨z.proj, z.snd.val⟩ : TotalSpace Unit V)) := continuous_induced_dom
    exact hlift.comp hinc
  have hidentity : Continuous (fun z : TotalSpace Unit Q ↦
      (⟨z.proj, z.snd⟩ : TotalSpace Unit (f *ᵖ P))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit P f).continuous_iff]
    exact continuous_proj.prodMk hparity
  let e (x : X) : Q x ≃ₗ[ℂ] (f *ᵖ P) x :=
    { toFun w := ⟨w.val, w.property⟩
      invFun w := ⟨w.val, w.property⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  have hforward : Continuous (fun z : TotalSpace Unit Q ↦
      (⟨z.proj, e z.proj z.snd⟩ : TotalSpace Unit (f *ᵖ P))) :=
    hidentity.congr (fun z ↦ congrArg (TotalSpace.mk z.proj) (Subtype.ext rfl))
  let H : Hom Q (f *ᵖ P) :=
    { linearMap x := (e x).toLinearMap
      continuous_total := hforward }
  exact H.toIso (fun x ↦ (e x).bijective)

-- The exterior quotient topology is checked on its original wedge generators.
/-- Implementation adapter for the vector-preserving exterior-parity pullback.
It retains the original exterior quotient topology and the specified pullback topology. -/
theorem exteriorParity_pullback_comparison (f : C(X, Y)) (i : ZMod 2) :
    ∃ e : Iso (fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i)
        (f *ᵖ fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i),
      ∀ x w, e.linearEquiv x w = w := by
  exact ⟨exteriorParityPullbackIso E f i, fun _ _ ↦ rfl⟩

private theorem topology_eq_of_identityHomeomorph {W : Type*}
    (a b : TopologicalSpace W) (e : @Homeomorph W W a b) (identity : ∀ w, e w = w) :
    a = b := by
  let inverse := @Homeomorph.symm W W a b e
  have forward : @Continuous W W a b id :=
    @Continuous.congr W W a b _ _ (@Homeomorph.continuous W W a b e) identity
  have backward : @Continuous W W b a id :=
    @Continuous.congr W W b a _ _ (@Homeomorph.continuous W W b a inverse) fun w ↦
      (congrArg inverse (identity w).symm).trans (@Homeomorph.symm_apply_apply W W a b e w)
  exact le_antisymm (continuous_id_iff_le.mp forward) (continuous_id_iff_le.mp backward)

/-- The native exterior-parity pullback uses the same topology on the same fibers. -/
theorem exteriorParityTopology_pullback_eq (f : C(X, Y)) (i : ZMod 2) :
    exteriorParityTopology (E := f *ᵖ E) i =
      Pullback.TotalSpace.topologicalSpace Unit
        (fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i) f := by
  let e := (exteriorParityPullbackIso E f i).totalHomeomorph
  exact topology_eq_of_identityHomeomorph _ _ e (fun _ ↦ rfl)

private def sumPullbackIso {G H : Y → Type _}
    [∀ y, AddCommGroup (G y)] [∀ y, Module ℂ (G y)]
    [∀ y, AddCommGroup (H y)] [∀ y, Module ℂ (H y)]
    [TopologicalSpace (TotalSpace Unit G)] [IsFiniteRank G]
    [TopologicalSpace (TotalSpace Unit H)] [IsFiniteRank H] (f : C(X, Y)) :
    Iso ((f *ᵖ G) ×ᵇ (f *ᵖ H)) (f *ᵖ (G ×ᵇ H)) := by
  let : IsFiniteRank (f *ᵖ G) := isFiniteRank_pullback (E := G) f
  let : IsFiniteRank (f *ᵖ H) := isFiniteRank_pullback (E := H) f
  let : IsFiniteRank (f *ᵖ (G ×ᵇ H)) := isFiniteRank_pullback (E := G ×ᵇ H) f
  let F : Hom ((f *ᵖ G) ×ᵇ (f *ᵖ H)) (f *ᵖ (G ×ᵇ H)) :=
    { linearMap _ := LinearMap.id
      continuous_total := by
        rw [(inducing_pullbackTotalSpaceEmbedding Unit (G ×ᵇ H) f).continuous_iff]
        apply continuous_proj.prodMk
        apply continuous_induced_rng.mpr
        exact ((Pullback.continuous_lift Unit G f).comp
          (continuous_sum_fst (E := f *ᵖ G) (F := f *ᵖ H))).prodMk
            ((Pullback.continuous_lift Unit H f).comp
              (continuous_sum_snd (E := f *ᵖ G) (F := f *ᵖ H))) }
  exact F.toIso (fun _ ↦ Function.bijective_id)

private theorem exteriorParityPullbackIso_tmul
    (f : C(X, Y)) (B : FiniteBundle Y) (i : ZMod 2) (x : X)
    (a : (f *ᵖ B.Fiber) x)
    (b : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i) :
    (TensorProduct.congr (LinearEquiv.refl ℂ ((f *ᵖ B.Fiber) x))
      ((exteriorParityPullbackIso E f i).linearEquiv x)) (a ⊗ₜ[ℂ] b) =
      TensorProduct.tmul (M := B.Fiber (f x))
        (N := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E (f x))) i) ℂ a b := by
  exact TensorProduct.congr_tmul _ _ a b

private def tensorParityPullbackIso (f : C(X, Y)) (B : FiniteBundle Y) (i : ZMod 2) :
    Iso (fun x : X ↦ (B.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i)
        (f *ᵖ fun y ↦ B.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i) := by
  let P : ZMod 2 → Y → Type _ := fun i y ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i
  let Q : ZMod 2 → X → Type _ := fun i x ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i
  let : IsFiniteRank (P i) := isFiniteRank_exteriorParity (E := E) i
  let p := exteriorParityPullbackIso E f i
  let u : Iso (fun x : X ↦ (B.pullback f).Fiber x ⊗[ℂ] Q i x)
      (fun x : X ↦ (f *ᵖ B.Fiber) x ⊗[ℂ] (f *ᵖ (P i)) x) :=
    (Iso.refl (f *ᵖ B.Fiber)).tensor p
  let t : Iso (f *ᵖ fun y ↦ B.Fiber y ⊗[ℂ] P i y)
      (fun x : X ↦ (f *ᵖ B.Fiber) x ⊗[ℂ] (f *ᵖ (P i)) x) :=
    pullbackTensorIso (E := B.Fiber) (F := P i) f
  exact u.trans t.symm

private theorem tensorParityPullbackIso_tmul
    (f : C(X, Y)) (B : FiniteBundle Y) (i : ZMod 2) (x : X)
    (a : (f *ᵖ B.Fiber) x)
    (b : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i) :
    (tensorParityPullbackIso E f B i).linearEquiv x (a ⊗ₜ[ℂ] b) =
      TensorProduct.tmul (M := B.Fiber (f x))
        (N := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E (f x))) i) ℂ a b := by
  exact exteriorParityPullbackIso_tmul E f B i x a b

private theorem tensorParityPullbackIso_tmul_canonical
    (f : C(X, Y)) (B : FiniteBundle Y) (i : ZMod 2) (x : X)
    (a : B.Fiber (f x))
    (b : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E (f x))) i) :
    let V := B.Fiber (f x) ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E (f x))) i
    let g : V ≃ₗ[ℂ] V := (tensorParityPullbackIso E f B i).linearEquiv x
    g (a ⊗ₜ[ℂ] b) = a ⊗ₜ[ℂ] b := by
  rfl

private theorem tensorParityPullbackIso_apply
    (f : C(X, Y)) (B : FiniteBundle Y) (i : ZMod 2) (x : X)
    (w : (B.pullback f).Fiber x ⊗[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) i) :
    (tensorParityPullbackIso E f B i).linearEquiv x w = w := by
  let V := B.Fiber (f x) ⊗[ℂ]
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E (f x))) i
  let w₀ : V := w
  let g : V ≃ₗ[ℂ] V := (tensorParityPullbackIso E f B i).linearEquiv x
  have hg : g = LinearEquiv.refl ℂ V := by
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    exact tensorParityPullbackIso_tmul_canonical E f B i x
  have he := congrArg (fun e : V ≃ₗ[ℂ] V ↦ e w₀) hg
  exact he

private def thomTensorPullbackIso (J K : FiniteBundle Y) (f : C(X, Y)) :
    Iso
      (fun x : X ↦ ((J.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 0) ×
        ((K.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 1))
      (f *ᵖ fun y : Y ↦ (J.Fiber y ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 0) ×
        (K.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 1)) := by
  let P : ZMod 2 → Y → Type _ := fun i y ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) i
  let : IsFiniteRank (P 0) := isFiniteRank_exteriorParity (E := E) 0
  let : IsFiniteRank (P 1) := isFiniteRank_exteriorParity (E := E) 1
  let s := sumPullbackIso
    (G := fun y ↦ J.Fiber y ⊗[ℂ] P 0 y)
    (H := fun y ↦ K.Fiber y ⊗[ℂ] P 1 y) f
  exact ((tensorParityPullbackIso E f J 0).sum (tensorParityPullbackIso E f K 1)).trans s

private theorem thomTensorPullbackIso_apply (J K : FiniteBundle Y) (f : C(X, Y))
    (x : X)
    (w : ((J.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 0) ×
        ((K.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 1)) :
    (thomTensorPullbackIso E J K f).linearEquiv x w = w := by
  apply Prod.ext
  · exact tensorParityPullbackIso_apply E f J 0 x w.1
  · exact tensorParityPullbackIso_apply E f K 1 x w.2

-- Check pure tensors before composing the original direct-sum pullback maps.
/-- Implementation adapter for the tensor-sum bundles used by the supported Thom symbol.
The specified continuous isomorphism preserves each original vector. -/
theorem thomTensor_pullback_comparison (J K : FiniteBundle Y) (f : C(X, Y)) :
    ∃ e : Iso
      (fun x : X ↦ ((J.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 0) ×
        ((K.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 1))
      (f *ᵖ fun y : Y ↦ (J.Fiber y ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 0) ×
        (K.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 1)),
      ∀ x w, e.linearEquiv x w = w := by
  exact ⟨thomTensorPullbackIso E J K f, thomTensorPullbackIso_apply E J K f⟩

private def iteratedTotalPullbackIso (f : C(X, Y)) (S : Y → Type*)
    [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)] [TopologicalSpace (TotalSpace Unit S)] :
    Iso ((π Unit (f *ᵖ E)) *ᵖ (f *ᵖ S))
      ((pullbackTotalMap E f) *ᵖ ((π Unit E) *ᵖ S)) := by
  let pX : C(TotalSpace Unit (f *ᵖ E), X) := ⟨π Unit (f *ᵖ E), continuous_proj⟩
  let pY : C(TotalSpace Unit E, Y) := ⟨π Unit E, continuous_proj⟩
  let q := pullbackTotalMap E f
  exact (pullbackCompIso (E := S) f pX).trans (pullbackCompIso (E := S) pY q).symm

private theorem iteratedTotalPullbackIso_apply (f : C(X, Y)) (S : Y → Type*)
    [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)] [TopologicalSpace (TotalSpace Unit S)]
    (z : TotalSpace Unit (f *ᵖ E)) (w : S (f z.proj)) :
    (iteratedTotalPullbackIso E f S).linearEquiv z w = w := by
  let pX : C(TotalSpace Unit (f *ᵖ E), X) := ⟨π Unit (f *ᵖ E), continuous_proj⟩
  let pY : C(TotalSpace Unit E, Y) := ⟨π Unit E, continuous_proj⟩
  let q := pullbackTotalMap E f
  let u := pullbackCompIso (E := S) f pX
  let v := pullbackCompIso (E := S) pY q
  refine (Iso.trans_linearEquiv_apply u v.symm z w).trans ?_
  have hu : u.linearEquiv z w = w := pullbackCompIso_apply (E := S) f pX z w
  refine (congrArg (v.symm.linearEquiv z) hu).trans ?_
  have hv (v₀ : S (f z.proj)) := pullbackCompIso_apply (E := S) pY q z v₀
  exact (hv (v.symm.linearEquiv z w)).symm.trans ((v.linearEquiv z).apply_symm_apply w)

private def totalPullbackIso_of_base (f : C(X, Y))
    (D : X → Type*) (S : Y → Type*)
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)] [TopologicalSpace (TotalSpace Unit D)]
    [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)] [TopologicalSpace (TotalSpace Unit S)]
    (e : Iso D (f *ᵖ S)) :
    Iso ((π Unit (f *ᵖ E)) *ᵖ D) ((pullbackTotalMap E f) *ᵖ ((π Unit E) *ᵖ S)) := by
  let pX : C(TotalSpace Unit (f *ᵖ E), X) := ⟨π Unit (f *ᵖ E), continuous_proj⟩
  let e₀ := e.pullback pX
  let u := iteratedTotalPullbackIso E f S
  exact e₀.trans u

private theorem totalPullbackIso_of_base_apply (f : C(X, Y))
    (D : X → Type*) (S : Y → Type*)
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)] [TopologicalSpace (TotalSpace Unit D)]
    [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)] [TopologicalSpace (TotalSpace Unit S)]
    (e : Iso D (f *ᵖ S)) (z : TotalSpace Unit (f *ᵖ E)) (w : D z.proj) :
    (totalPullbackIso_of_base E f D S e).linearEquiv z w = e.linearEquiv z.proj w := by
  let pX : C(TotalSpace Unit (f *ᵖ E), X) := ⟨π Unit (f *ᵖ E), continuous_proj⟩
  let e₀ := e.pullback pX
  let u := iteratedTotalPullbackIso E f S
  exact iso_trans_value_of_values e₀ u z w _ (e.linearEquiv z.proj w) rfl
    (iteratedTotalPullbackIso_apply E f S z (e.linearEquiv z.proj w))

universe fiber

private theorem totalPullbackIso_preserves_values (f : C(X, Y))
    (D : X → Type fiber) (S : Y → Type fiber)
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)] [TopologicalSpace (TotalSpace Unit D)]
    [∀ y, AddCommGroup (S y)] [∀ y, Module ℂ (S y)] [TopologicalSpace (TotalSpace Unit S)]
    (e : Iso D (f *ᵖ S)) (he : ∀ x w, HEq (e.linearEquiv x w) w)
    (z : TotalSpace Unit (f *ᵖ E)) (w : D z.proj) :
    HEq ((totalPullbackIso_of_base E f D S e).linearEquiv z w) w :=
  (heq_of_eq (totalPullbackIso_of_base_apply E f D S e z w)).trans (he z.proj w)

private theorem thomTensorPullbackIso_heq (J K : FiniteBundle Y) (f : C(X, Y))
    (x : X)
    (w : ((J.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 0) ×
        ((K.pullback f).Fiber x ⊗[ℂ]
          CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((f *ᵖ E) x)) 1)) :
    HEq ((thomTensorPullbackIso E J K f).linearEquiv x w) w :=
  heq_of_eq (thomTensorPullbackIso_apply E J K f x w)

/-- The even summand with coefficient bundle `J` and odd summand with coefficient bundle `K`. -/
abbrev thomTensorFamily (J K : FiniteBundle Y) : Y → Type _ := fun y ↦
  (J.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 0) ×
    (K.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 1)

/-- The total topology induced by the two tensor summands. -/
abbrev thomTensorTopology (J K : FiniteBundle Y) :
    TopologicalSpace (TotalSpace Unit (thomTensorFamily E J K)) :=
  sumTopology (E := fun y ↦ J.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 0)
    (F := fun y ↦ K.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 1)

/-- The two exterior tensor summands have locally finite rank. -/
theorem thomTensorRank (J K : FiniteBundle Y) :
    letI := thomTensorTopology E J K
    IsFiniteRank (thomTensorFamily E J K) :=
  isFiniteRank_sum
    (E := fun y ↦ J.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 0)
    (F := fun y ↦ K.Fiber y ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E y)) 1)

/-- The actual total-space lift preserves each original Thom tensor vector. -/
theorem thomTensor_totalPullback_comparison (J K : FiniteBundle Y) (f : C(X, Y)) :
    letI := thomTensorTopology (f *ᵖ E) (J.pullback f) (K.pullback f)
    letI := thomTensorTopology E J K
    ∃ e : Iso ((π Unit (f *ᵖ E)) *ᵖ (thomTensorFamily (f *ᵖ E) (J.pullback f) (K.pullback f)))
      ((pullbackTotalMap E f) *ᵖ ((π Unit E) *ᵖ (thomTensorFamily E J K))),
      ∀ x w, HEq (e.linearEquiv x w) w := by
  let D := thomTensorFamily (f *ᵖ E) (J.pullback f) (K.pullback f)
  let S := thomTensorFamily E J K
  let e : Iso D (f *ᵖ S) := thomTensorPullbackIso E J K f
  let u := totalPullbackIso_of_base E f D S e
  have ht := totalPullbackIso_preserves_values E f D S e (thomTensorPullbackIso_heq E J K f)
  exact ⟨u, ht⟩

private abbrev FiberAlgebra {X : Type*} (E : X → Type*) :=
  (groups : ∀ x, AddCommGroup (E x)) × (∀ x, @Module ℂ (E x) _ (groups x).toAddCommMonoid)

private def thomTensorComparison {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : Y → Type*) [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [TopologicalSpace (TotalSpace Unit E)]
    (J K : FiniteBundle Y) (f : C(X, Y)) (algebra : FiberAlgebra (f *ᵖ E)) : Prop :=
  let source := @thomTensorFamily X _ (f *ᵖ E) algebra.1 algebra.2 (J.pullback f) (K.pullback f)
  letI : TopologicalSpace (TotalSpace Unit source) :=
    @thomTensorTopology X _ (f *ᵖ E) algebra.1 algebra.2 _ (J.pullback f) (K.pullback f)
  letI := thomTensorTopology E J K
  ∃ e : Iso ((π Unit (f *ᵖ E)) *ᵖ source)
    ((pullbackTotalMap E f) *ᵖ ((π Unit E) *ᵖ (thomTensorFamily E J K))),
    ∀ x w, HEq (e.linearEquiv x w) w

/-- The total-space comparison expressed using the original fiber groups and scalar actions. -/
theorem thomTensor_totalPullback_comparison_on_original_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : Y → Type*) [groups : ∀ y, AddCommGroup (E y)] [scalars : ∀ y, Module ℂ (E y)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (J K : FiniteBundle Y) (f : C(X, Y)) :
    let source := @thomTensorFamily X _ (f *ᵖ E) (fun x ↦ groups (f x))
      (fun x ↦ scalars (f x)) (J.pullback f) (K.pullback f)
    letI : TopologicalSpace (TotalSpace Unit source) :=
      @thomTensorTopology X _ (f *ᵖ E) (fun x ↦ groups (f x))
        (fun x ↦ scalars (f x)) _ (J.pullback f) (K.pullback f)
    letI := thomTensorTopology E J K
    ∃ e : Iso ((π Unit (f *ᵖ E)) *ᵖ source)
      ((pullbackTotalMap E f) *ᵖ ((π Unit E) *ᵖ (thomTensorFamily E J K))),
      ∀ x w, HEq (e.linearEquiv x w) w := by
  change thomTensorComparison E J K f ⟨fun x ↦ groups (f x), fun x ↦ scalars (f x)⟩
  let native : FiberAlgebra (f *ᵖ E) :=
    ⟨pullbackAddCommGroup (E := E) f, instModulePullback ℂ E f⟩
  have halgebra : native = ⟨fun x ↦ groups (f x), fun x ↦ scalars (f x)⟩ := rfl
  rw [← halgebra]
  exact thomTensor_totalPullback_comparison E J K f

end PullbackFunctor

end AtiyahSinger.ComplexBundle
