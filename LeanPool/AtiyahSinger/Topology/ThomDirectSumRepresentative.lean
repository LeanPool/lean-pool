/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomDirectSumSymbol

/-!
# Supported Thom representatives and cutoff comparison

The first and transported Thom triples retain their boundary maps and controls.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

private theorem thomTensorSymbol_intertwines
    {A₀ : Type (0)} {A₁ : Type (0)} {B₀ : Type (u_2)} {B₁ : Type (u_2)} {W : Type (u_3)}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (d : A₀ →ₗ[ℂ] A₁) (d' : A₁ →ₗ[ℂ] A₀)
    (e : B₀ →ₗ[ℂ] B₁) (e' : B₁ →ₗ[ℂ] B₀)
    (u : A₀ →ₗ[ℂ] B₀) (v : A₁ →ₗ[ℂ] B₁) (w : W)
    (h : ∀ x, v (d x) = e (u x)) (h' : ∀ x, u (d' x) = e' (v x)) :
    ((TensorProduct.map v LinearMap.id).prodMap (TensorProduct.map u LinearMap.id)).comp
        (thomTensorSymbol d d' w) =
      (thomTensorSymbol e e' w).comp
        ((TensorProduct.map u LinearMap.id).prodMap (TensorProduct.map v LinearMap.id)) := by
  as_aux_lemma =>
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
      intro a b <;> apply Prod.ext <;> simp [thomTensorSymbol, h, h']

private theorem cutoffLinearMap_congr_apply_symm
    {X : Type (max u_1 u_2)} [TopologicalSpace X] {E : X → Type (u_2)}
    {F : X → Type (u_2)}
    {G : X → Type (0)}
    {H : X → Type (0)}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [TopologicalSpace (TotalSpace Unit G)] [TopologicalSpace (TotalSpace Unit H)]
    (a : CompactSupportTriple E F)
    (u : Iso E G) (v : Iso F H) (ρ : C(X, I)) (x : X) (w : G x) :
    (v.linearEquiv x).symm ((a.congr u v).cutoffLinearMap ρ x w) =
      a.cutoffLinearMap ρ x ((u.linearEquiv x).symm w) := by
  classical
  let targetInverse := (v.linearEquiv x).symm
  let z := (u.linearEquiv x).symm w
  by_cases hx : x ∈ a.control
  · exact (congrArg targetInverse ((a.congr u v).cutoffLinearMap_apply_of_mem ρ x hx w)).trans
      ((map_zero targetInverse).trans (a.cutoffLinearMap_apply_of_mem ρ x hx z).symm)
  · have h := CompactSupportTriple.congr_apply a u v ⟨x, hx⟩ w
    have hboundary := (congrArg targetInverse h).trans ((v.linearEquiv x).symm_apply_apply _)
    exact (congrArg targetInverse ((a.congr u v).cutoffLinearMap_apply_of_not_mem ρ x hx w)).trans
      ((map_smul targetInverse _ _).trans
        ((congrArg (((ρ x : ℝ) : ℂ) • ·) hboundary).trans
        (a.cutoffLinearMap_apply_of_not_mem ρ x hx z).symm))

private theorem cutoffLinearMap_eq_smul_of_boundary
    {Y : Type*} [TopologicalSpace Y] {A B : Y → Type*}
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    (a : CompactSupportTriple A B) (ψ : C(Y, I))
    (hzero : ∀ y ∈ a.control, ψ y = 0)
    (d : ∀ y, A y →ₗ[ℂ] B y)
    (hd : ∀ (y : (a.controlᶜ : Set Y)) w, a.boundary.linearEquiv y w = d y.val w)
    (y : Y) (w : A y) : a.cutoffLinearMap ψ y w = (ψ y : ℂ) • d y w := by
  classical
  by_cases hy : y ∈ a.control
  · exact (a.cutoffLinearMap_apply_of_mem ψ y hy w).trans (by simp [hzero y hy])
  · exact (a.cutoffLinearMap_apply_of_not_mem ψ y hy w).trans
      (congrArg (((ψ y : ℝ) : ℂ) • ·) (hd ⟨y, hy⟩ w))

private theorem cutoffLinearMap_congr_smul_of_boundary
    {X : Type (max u_1 u_2)} [TopologicalSpace X] {E : X → Type (u_2)}
    {F : X → Type (u_2)}
    {G : X → Type (0)}
    {H : X → Type (0)}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [TopologicalSpace (TotalSpace Unit G)] [TopologicalSpace (TotalSpace Unit H)]
    (a : CompactSupportTriple E F) (u : Iso E G) (v : Iso F H) (ρ : C(X, I))
    (hzero : ∀ x ∈ a.control, ρ x = 0)
    (d : ∀ x, E x →ₗ[ℂ] F x)
    (hd : ∀ (x : (a.controlᶜ : Set X)) w, a.boundary.linearEquiv x w = d x.val w)
    (x : X) (w : G x) :
    (v.linearEquiv x).symm ((a.congr u v).cutoffLinearMap ρ x w) =
      (ρ x : ℂ) • d x ((u.linearEquiv x).symm w) :=
  (cutoffLinearMap_congr_apply_symm a u v ρ x w).trans
    (cutoffLinearMap_eq_smul_of_boundary a ρ hzero d hd x ((u.linearEquiv x).symm w))

private theorem resized_cutoffLinearMap_smul_of_boundary
    {X : Type (max u_1 u_2)} [TopologicalSpace X] {E F : X → Type u_2}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (a : CompactSupportTriple E F) (ρ : C(X, I)) (hzero : ∀ x ∈ a.control, ρ x = 0)
    (d : ∀ x, E x →ₗ[ℂ] F x)
    (hd : ∀ (x : (a.controlᶜ : Set X)) w, a.boundary.linearEquiv x w = d x.val w)
    (x : X) (w : a.toSupportBundleTriple.source.Fiber x) :
    ((smallBundleIso F).linearEquiv x).symm
        (a.toSupportBundleTriple.datum.cutoffLinearMap ρ x w) =
      (ρ x : ℂ) • d x (((smallBundleIso E).linearEquiv x).symm w) :=
  cutoffLinearMap_congr_smul_of_boundary a (smallBundleIso E) (smallBundleIso F) ρ hzero d hd x w

private theorem resized_inverse_cutoffLinearMap_smul_of_boundary
    {X : Type (max u_1 u_2)} [TopologicalSpace X] {E F : X → Type u_2}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (a : CompactSupportTriple E F) (ρ : C(X, I)) (hzero : ∀ x ∈ a.control, ρ x = 0)
    (g : ∀ x, F x →ₗ[ℂ] E x) (r : X → ℝ)
    (hg : ∀ (x : (a.controlᶜ : Set X)) w,
      a.inverse.boundary.linearEquiv x w = (-(r x.val : ℂ)⁻¹ • g x.val) w)
    (x : X) (w : a.toSupportBundleTriple.target.Fiber x) :
    ((smallBundleIso E).linearEquiv x).symm
        (a.toSupportBundleTriple.datum.inverse.cutoffLinearMap ρ x w) =
      (((ρ x : ℝ) / r x : ℝ) : ℂ) • (-g x) (((smallBundleIso F).linearEquiv x).symm w) := by
  change ((smallBundleIso E).linearEquiv x).symm
    ((a.congr (smallBundleIso E) (smallBundleIso F)).inverse.cutoffLinearMap ρ x w) = _
  rw [CompactSupportTriple.congr_inverse]
  refine (cutoffLinearMap_congr_smul_of_boundary a.inverse (smallBundleIso F)
    (smallBundleIso E) ρ hzero (fun y ↦ -(r y : ℂ)⁻¹ • g y) hg x w).trans ?_
  simp only [LinearMap.smul_apply, LinearMap.neg_apply, smul_neg, neg_smul, smul_smul,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]

private theorem exists_thomTensorSymbol_nativeComparison {X : Type (max u_1 u_2)}
    {Z : Type (max (max u_1 u_2) u_3)}
    [TopologicalSpace X] [TopologicalSpace Z]
    (q : C(Z, X)) (F : X → Type (u_3))
    (A : X → Type (u_2))
    (B : X → Type (u_2))
    (J : X → Type (0))
    (K : X → Type (0))
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (J x)] [∀ x, Module ℂ (J x)]
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
    [TopologicalSpace (TotalSpace Unit F)]
    [TopologicalSpace (TotalSpace Unit A)]
    [TopologicalSpace (TotalSpace Unit B)]
    [TopologicalSpace (TotalSpace Unit J)]
    [TopologicalSpace (TotalSpace Unit K)]
    (hF : ContinuousHermitianMetric F) (u : Iso J A) (v : Iso K B)
    (d : ∀ x, J x →ₗ[ℂ] K x) (d' : ∀ x, K x →ₗ[ℂ] J x)
    (e : ∀ x, A x →ₗ[ℂ] B x) (e' : ∀ x, B x →ₗ[ℂ] A x)
    (ν : ∀ z, F (q z))
    (hd : ∀ x w, v.linearEquiv x (d x w) = e x (u.linearEquiv x w))
    (hd' : ∀ x w, u.linearEquiv x (d' x w) = e' x (v.linearEquiv x w)) :
    let := fun x ↦ (hF.toCore x).toNormedAddCommGroup
    let := fun x ↦ InnerProductSpace.ofCore (hF.toCore x).toCore
    let P (i : ZMod 2) := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
    ∃ N₀ : Iso (q *ᵖ fun x ↦ (J x ⊗[ℂ] P 0 x) × (K x ⊗[ℂ] P 1 x))
          (q *ᵖ fun x ↦ (A x ⊗[ℂ] P 0 x) × (B x ⊗[ℂ] P 1 x)),
      ∃ N₁ : Iso (q *ᵖ fun x ↦ (K x ⊗[ℂ] P 0 x) × (J x ⊗[ℂ] P 1 x))
          (q *ᵖ fun x ↦ (B x ⊗[ℂ] P 0 x) × (A x ⊗[ℂ] P 1 x)),
        ∀ (z : Z) (w : (J (q z) ⊗[ℂ] P 0 (q z)) × (K (q z) ⊗[ℂ] P 1 (q z))),
          N₁.linearEquiv z (thomTensorSymbol (d (q z)) (d' (q z)) (ν z) w) =
            thomTensorSymbol (e (q z)) (e' (q z)) (ν z) (N₀.linearEquiv z w) := by
  intro instNormed instInner P
  let := instNormed
  let := instInner
  let P' (i : ZMod 2) : X → Type _ := fun x ↦ P i x
  let N₀ := ((u.tensor (Iso.refl (P' 0))).sum (v.tensor (Iso.refl (P' 1)))).pullback q
  let N₁ := ((v.tensor (Iso.refl (P' 0))).sum (u.tensor (Iso.refl (P' 1)))).pullback q
  refine ⟨N₀, N₁, ?_⟩
  intro z w
  exact LinearMap.congr_fun (thomTensorSymbol_intertwines
    (d (q z)) (d' (q z)) (e (q z)) (e' (q z))
    (u.linearEquiv (q z)).toLinearMap (v.linearEquiv (q z)).toLinearMap
    (ν z) (hd (q z)) (hd' (q z))) w

private theorem congr_pullback_boundary_value
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Y → Type*} {C D : Z → Type*}
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [∀ z, AddCommGroup (C z)] [∀ z, Module ℂ (C z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    [TopologicalSpace (TotalSpace Unit C)] [TopologicalSpace (TotalSpace Unit D)]
    (r : C(Z, Y)) (hr : IsProperMap r) (c : CompactSupportTriple A B)
    (u : Iso C (r *ᵖ A)) (v : Iso D (r *ᵖ B))
    (p : ∀ y, A y →ₗ[ℂ] B y) (q : ∀ z, C z →ₗ[ℂ] D z)
    (hp : ∀ (y : (c.controlᶜ : Set Y)) w, c.boundary.linearEquiv y w = p y.val w)
    (h : ∀ z w, p (r z) (u.linearEquiv z w) = v.linearEquiv z (q z w)) :
    ∀ (z : (((c.pullback r hr).congr u.symm v.symm).controlᶜ : Set Z)) (w : C z.val),
      ((c.pullback r hr).congr u.symm v.symm).boundary.linearEquiv z w = q z.val w := by
  intro z w
  let w' := u.linearEquiv z.val w
  have h0 := CompactSupportTriple.congr_apply (c.pullback r hr) u.symm v.symm z w
  have h1 := CompactSupportTriple.pullback_apply c r hr z w'
  have h2 := hp ⟨r z.val, z.property⟩ w'
  have h3 := h z.val w
  exact h0.trans ((congrArg (v.linearEquiv z.val).symm (h1.trans (h2.trans h3))).trans
    ((v.linearEquiv z.val).symm_apply_apply _))

private theorem inverse_apply_of_boundary_rightInverse
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (e : A ≃ₗ[ℂ] B) (d : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] A)
    (he : ∀ v, e v = d v) (hinv : ∀ w, d (g w) = w) (w : B) : e.symm w = g w :=
  e.injective ((e.apply_symm_apply w).trans ((he (g w)).trans (hinv w)).symm)

private theorem rightInverse_smul_of_comp
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (d : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] A) (a : ℂ) (ha : a ≠ 0)
    (h : d.comp g = -a • LinearMap.id) : Function.RightInverse (-a⁻¹ • g) d := by
  intro w
  rw [LinearMap.smul_apply, map_smul]
  change -a⁻¹ • (d.comp g) w = w
  rw [h, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ ha, one_smul]

private theorem resized_inverse_cutoffLinearMap_of_boundary_comp
    {X : Type (max u_1 u_2)} [TopologicalSpace X] {E F : X → Type u_2}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (t : CompactSupportTriple E F) (ρ : C(X, I)) (hzero : ∀ x ∈ t.control, ρ x = 0)
    (d : ∀ x, E x →ₗ[ℂ] F x) (g : ∀ x, F x →ₗ[ℂ] E x) (r : X → ℝ)
    (hd : ∀ (x : (t.controlᶜ : Set X)) w, t.boundary.linearEquiv x w = d x.val w)
    (hr : ∀ x ∉ t.control, r x ≠ 0) (hcomp : ∀ x, (d x).comp (g x) = -(r x : ℂ) • LinearMap.id)
    (x : X) (w : t.toSupportBundleTriple.target.Fiber x) :
    ((smallBundleIso E).linearEquiv x).symm
        (t.toSupportBundleTriple.datum.inverse.cutoffLinearMap ρ x w) =
      (((ρ x : ℝ) / r x : ℝ) : ℂ) • (-g x) (((smallBundleIso F).linearEquiv x).symm w) := by
  refine resized_inverse_cutoffLinearMap_smul_of_boundary t ρ hzero g r (fun y v ↦ ?_) x w
  apply inverse_apply_of_boundary_rightInverse (t.boundary.linearEquiv y) (d y.val)
  · exact hd y
  · exact rightInverse_smul_of_comp (d y.val) (g y.val) (r y.val : ℂ)
      (Complex.ofReal_ne_zero.mpr (hr y.val y.property)) (hcomp y.val)

private theorem resized_cutoff_maps_of_boundary_comp
    {X : Type (max u_1 u_2)} [TopologicalSpace X] {E F : X → Type u_2}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (t : CompactSupportTriple E F) (ρ : C(X, I)) (hzero : ∀ x ∈ t.control, ρ x = 0)
    (d : ∀ x, E x →ₗ[ℂ] F x) (g : ∀ x, F x →ₗ[ℂ] E x) (r : X → ℝ)
    (hd : ∀ (x : (t.controlᶜ : Set X)) w, t.boundary.linearEquiv x w = d x.val w)
    (hr : ∀ x ∉ t.control, r x ≠ 0) (hcomp : ∀ x, (d x).comp (g x) = -(r x : ℂ) • LinearMap.id) :
    let e := smallBundleIso E
    let f := smallBundleIso F
    let b := t.toSupportBundleTriple
    (∀ (x : X) (w : b.source.Fiber x),
      (f.linearEquiv x).symm (b.datum.cutoffLinearMap ρ x w) =
        (ρ x : ℂ) • d x ((e.linearEquiv x).symm w)) ∧
    ∀ (x : X) (w : b.target.Fiber x),
      (e.linearEquiv x).symm (b.datum.inverse.cutoffLinearMap ρ x w) =
        (((ρ x : ℝ) / r x : ℝ) : ℂ) • (-g x) ((f.linearEquiv x).symm w) :=
  ⟨resized_cutoffLinearMap_smul_of_boundary t ρ hzero d hd,
    resized_inverse_cutoffLinearMap_of_boundary_comp t ρ hzero d g r hd hr hcomp⟩

/-- The second cutoff and vector norm give strict positivity off the common zero control. -/
theorem cutoff_sum_pos {Y Z : Type*} [NormedAddCommGroup Z]
    (ψ : Y → I) (a : Y → ℝ) (M : Set Y)
    (hnonneg : ∀ y, 0 ≤ a y) (hone : ∀ y ∉ M, ψ y = 1)
    (hpos : ∀ y ∉ M, 0 < a y) (y : Y) (z : Z) (hz : ¬ (y ∈ M ∧ z = 0)) :
    0 < (ψ y : ℝ) * a y + ‖z‖ ^ 2 := by
  by_cases h : z = 0
  · have hy : y ∉ M := fun hy ↦ hz ⟨hy, h⟩
    simpa only [hone y hy, Set.Icc.coe_one, one_mul, h,
      norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hpos y hy
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (ψ y).property.1 (hnonneg y))
      (sq_pos_of_pos (norm_pos_iff.mpr h))

omit [LocallyCompactSpace X] in
private theorem supportedThomTriple_cutoffMapsAndSquare (hE : ContinuousHermitianMetric E)
    (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (ha : a.datum.control ⊆ U)
    (hρzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L) (hρone : ∀ x ∉ L, ρ x = 1) :
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (hE.toCore x).toCore
    let Y := TotalSpace Unit E
    let p : C(Y, X) := ⟨π Unit E, continuous_proj⟩
    let P (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let A := fun x ↦ (a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)
    let b₀ : CompactSupportTriple (p *ᵖ A) (p *ᵖ B) :=
      supportedThomTriple E hE.continuous_pairing a ρ U hU ha hρzero L hL hρone
    let D (y : Y) : (p *ᵖ A) y →ₗ[ℂ] (p *ᵖ B) y :=
      thomTensorSymbol (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let G (y : Y) : (p *ᵖ B) y →ₗ[ℂ] (p *ᵖ A) y :=
      thomTensorSymbolReverse (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let aScalar (y : Y) : ℝ := (ρ y.proj : ℝ) ^ 2 + ‖y.snd‖ ^ 2
    (∀ y : Y,
      (G y).comp (D y) = -(aScalar y : ℂ) • LinearMap.id (R := ℂ) (M := A y.proj) ∧
      (D y).comp (G y) = -(aScalar y : ℂ) • LinearMap.id (R := ℂ) (M := B y.proj)) ∧
    b₀.control = {y : Y | y.proj ∈ L ∧ y.snd = (0 : E y.proj)} ∧
    (∀ (y : Y), y ∉ b₀.control → aScalar y ≠ 0) ∧
    ∀ ψ : C(Y, I), (∀ y ∈ b₀.control, ψ y = 0) →
      let source := smallBundleIso (p *ᵖ A)
      let target := smallBundleIso (p *ᵖ B)
      let b := b₀.toSupportBundleTriple
      (∀ (y : Y) (w : b.source.Fiber y),
        (target.linearEquiv y).symm (b.datum.cutoffLinearMap ψ y w) =
          (ψ y : ℂ) • D y ((source.linearEquiv y).symm w)) ∧
      ∀ (y : Y) (w : b.target.Fiber y),
        (source.linearEquiv y).symm (b.datum.inverse.cutoffLinearMap ψ y w) =
          (((ψ y : ℝ) / aScalar y : ℝ) : ℂ) • (-G y) ((target.linearEquiv y).symm w) := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (hE.toCore x).toCore
  intro Y p P A B b₀ D G aScalar
  have hsquare (y : Y) :
      (G y).comp (D y) = -(aScalar y : ℂ) • LinearMap.id (R := ℂ) (M := A y.proj) ∧
        (D y).comp (G y) = -(aScalar y : ℂ) • LinearMap.id (R := ℂ) (M := B y.proj) := by
    have hfirstSquare := a.datum.cutoffHom_inverse_comp ρ U hU ha hρzero y.proj
    exact thomTensorSymbol_square (a.datum.cutoffLinearMap ρ y.proj)
      (a.datum.inverse.cutoffLinearMap ρ y.proj) (ρ y.proj : ℝ) y.snd
      hfirstSquare.1 hfirstSquare.2
  have hboundary (y : (b₀.controlᶜ : Set Y)) (w : A y.val.proj) :
      b₀.boundary.linearEquiv y (show (p *ᵖ A) y.val from w) = D y.val w :=
    LinearMap.congr_fun
      (supportedThomTriple_boundary_toLinearMap E hE.continuous_pairing a
        ρ U hU ha hρzero L hL hρone y) w
  have hfirstControl : b₀.control = {y : Y | y.proj ∈ L ∧ y.snd = (0 : E y.proj)} := rfl
  have hfirstNonzero (y : Y) (hy : y ∉ b₀.control) : aScalar y ≠ 0 := by
    change (ρ y.proj : ℝ) ^ 2 + ‖y.snd‖ ^ 2 ≠ 0
    by_cases hyzero : y.snd = 0
    · have hbase : y.proj ∉ L := by
        intro h
        apply hy
        rw [hfirstControl]
        exact ⟨h, hyzero⟩
      rw [hρone y.proj hbase, hyzero]
      norm_num
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (norm_pos_iff.mpr hyzero)))
  refine ⟨hsquare, hfirstControl, hfirstNonzero, ?_⟩
  intro ψ hzero
  clear_value b₀ D G aScalar
  let E₀ := p *ᵖ A
  let E₁ := p *ᵖ B
  let t₀ : TopologicalSpace (TotalSpace Unit E₀) := Pullback.TotalSpace.topologicalSpace Unit A p
  let t₁ : TopologicalSpace (TotalSpace Unit E₁) := Pullback.TotalSpace.topologicalSpace Unit B p
  exact @resized_cutoff_maps_of_boundary_comp Y _ E₀ E₁ _ _ _ _ t₀ t₁
    (isFiniteRank_pullback p) (isFiniteRank_pullback p) b₀ ψ hzero D G aScalar
    hboundary hfirstNonzero (fun y ↦ (hsquare y).2)

/-- A supported first Thom representative with its original reciprocal symbol and control. -/
structure SupportedThomFirstStage
    {Y : Type (max u_1 u_2)} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (A B : Y → Type u_2) [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    (D : ∀ y, A y →ₗ[ℂ] B y) (G : ∀ y, B y →ₗ[ℂ] A y)
    (scalar : Y → ℝ) (control : Set Y) (thomClass : CompactSupportKZero Y) where
  /-- The first supported triple. -/
  representative : SupportBundleTriple Y
  /-- Its class is the original first Thom class. -/
  class_eq : thomClass = representative.compactSupportClass
  /-- The two reciprocal symbol identities. -/
  square : ∀ y, (G y).comp (D y) = -(scalar y : ℂ) • LinearMap.id ∧
    (D y).comp (G y) = -(scalar y : ℂ) • LinearMap.id
  /-- Exact zero-section control. -/
  control_eq : representative.datum.control = control
  /-- The scalar is nonzero outside the control. -/
  scalar_ne_zero : ∀ y ∉ representative.datum.control, scalar y ≠ 0
  /-- Comparison of the source fibers. -/
  source : Iso A representative.source.Fiber
  /-- Comparison of the target fibers. -/
  target : Iso B representative.target.Fiber
  /-- The two cutoff maps in the original fibers. -/
  cutoff_maps : ∀ ψ : C(Y, I), (∀ y ∈ representative.datum.control, ψ y = 0) →
    (∀ y (w : representative.source.Fiber y),
      (target.linearEquiv y).symm (representative.datum.cutoffLinearMap ψ y w) =
        (ψ y : ℂ) • D y ((source.linearEquiv y).symm w)) ∧
    ∀ y (w : representative.target.Fiber y),
      (source.linearEquiv y).symm (representative.datum.inverse.cutoffLinearMap ψ y w) =
        (((ψ y : ℝ) / scalar y : ℝ) : ℂ) • (-G y) ((target.linearEquiv y).symm w)

/-- Construct the first Thom representative and its two cutoff maps on the original fibers. -/
theorem exists_supportedThomFirstStage (hE : ContinuousHermitianMetric E)
    (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (ha : a.datum.control ⊆ U)
    (hρzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L) (hρone : ∀ x ∉ L, ρ x = 1) :
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (hE.toCore x).toCore
    let Y := TotalSpace Unit E
    let p : C(Y, X) := ⟨π Unit E, continuous_proj⟩
    let P (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let A := fun x ↦ (a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)
    let D (y : Y) : (p *ᵖ A) y →ₗ[ℂ] (p *ᵖ B) y :=
      thomTensorSymbol (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let G (y : Y) : (p *ᵖ B) y →ₗ[ℂ] (p *ᵖ A) y :=
      thomTensorSymbolReverse (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let aScalar (y : Y) : ℝ := (ρ y.proj : ℝ) ^ 2 + ‖y.snd‖ ^ 2
    Nonempty (SupportedThomFirstStage (p *ᵖ A) (p *ᵖ B) D G aScalar
      {y : Y | y.proj ∈ L ∧ y.snd = (0 : E y.proj)}
      (hE.supportedThomHom a.compactSupportClass)) := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦ InnerProductSpace.ofCore (hE.toCore x).toCore
  intro Y p P A B D G aScalar
  let b₀ : CompactSupportTriple (p *ᵖ A) (p *ᵖ B) :=
    supportedThomTriple E hE.continuous_pairing a ρ U hU ha hρzero L hL hρone
  let b := b₀.toSupportBundleTriple
  have hfirst : hE.supportedThomHom a.compactSupportClass = b.compactSupportClass :=
    supportedThomHom_class E hE.continuous_pairing a ρ U hU ha hρzero L hL hρone
  have hdata := supportedThomTriple_cutoffMapsAndSquare hE a ρ U hU ha hρzero L hL hρone
  have hb₀Control : b.datum.control = b₀.control :=
    CompactSupportTriple.toSupportBundleTriple_control b₀
  have hnonzero (y : Y) (hy : y ∉ b.datum.control) : aScalar y ≠ 0 :=
    hdata.2.2.1 y (hb₀Control ▸ hy)
  refine ⟨⟨b, hfirst, hdata.1, hb₀Control.trans hdata.2.1, hnonzero,
    smallBundleIso (p *ᵖ A), smallBundleIso (p *ᵖ B), ?_⟩⟩
  intro ψ hzero
  exact hdata.2.2.2 ψ (fun y hy ↦ hzero y (hb₀Control.symm ▸ hy))

/-- The supported Thom representative has the given control and original symbol. -/
theorem exists_supportedThomRepresentative (hE : ContinuousHermitianMetric E)
    (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (ha : a.datum.control ⊆ U)
    (hρzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L) (hρone : ∀ x ∉ L, ρ x = 1) :
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (hE.toCore x).toCore
    let Y := TotalSpace Unit E
    let p : C(Y, X) := ⟨π Unit E, continuous_proj⟩
    let P (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let A := fun x ↦ (a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)
    ∃ t : CompactSupportTriple (p *ᵖ A) (p *ᵖ B),
      hE.supportedThomHom a.compactSupportClass = t.compactSupportClass ∧
      t.control = {z : Y | z.proj ∈ L ∧ z.snd = (0 : E z.proj)} ∧
      ∀ (z : (t.controlᶜ : Set Y)) (w : A z.val.proj),
        t.boundary.linearEquiv z w = thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
          (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦ InnerProductSpace.ofCore (hE.toCore x).toCore
  intro Y p P A B
  let t : CompactSupportTriple (p *ᵖ A) (p *ᵖ B) :=
    supportedThomTriple E hE.continuous_pairing a ρ U hU ha hρzero L hL hρone
  have ht := supportedThomHom_class E hE.continuous_pairing a ρ U hU ha hρzero L hL hρone
  refine ⟨t, ht, rfl, fun z w ↦ ?_⟩
  exact LinearMap.congr_fun (supportedThomTriple_boundary_toLinearMap E
    hE.continuous_pairing a ρ U hU ha hρzero L hL hρone z) w

/-- A supported representative of the specified class, control and boundary symbol. -/
structure TransportedThomRepresentative {Z : Type*} [TopologicalSpace Z]
    [LocallyCompactSpace Z] [T2Space Z]
    (E F : Z → Type*) [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [IsFiniteRank E] [IsFiniteRank F]
    (thomClass : CompactSupportKZero Z) (control : Set Z)
    (symbol : ∀ z, E z →ₗ[ℂ] F z) where
  /-- The transported supported triple. -/
  datum : CompactSupportTriple E F
  /-- The specified transported class. -/
  class_eq : thomClass = datum.compactSupportClass
  /-- The exact transported control. -/
  control_eq : datum.control = control
  /-- The transported boundary is the supplied symbol. -/
  boundary_eq : ∀ (z : (datum.controlᶜ : Set Z)) w, datum.boundary.linearEquiv z w = symbol z w

/-- Transport the supported representative through a homeomorphism and both fiber isomorphisms. -/
theorem exists_homeomorphTransportedThomRepresentative
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] [T2Space Y] [LocallyCompactSpace Z] [T2Space Z]
    {A B : Y → Type*} {C D : Z → Type*}
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [∀ z, AddCommGroup (C z)] [∀ z, Module ℂ (C z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    [TopologicalSpace (TotalSpace Unit C)] [TopologicalSpace (TotalSpace Unit D)]
    [IsFiniteRank A] [IsFiniteRank B] [IsFiniteRank C] [IsFiniteRank D]
    (s : Y ≃ₜ Z) (t : CompactSupportTriple A B) (originalClass : CompactSupportKZero Y)
    (control : Set Y) (hclass : originalClass = t.compactSupportClass)
    (hcontrol : t.control = control)
    (original : ∀ y, A y →ₗ[ℂ] B y) (symbol : ∀ z, C z →ₗ[ℂ] D z)
    (ht : ∀ (y : (t.controlᶜ : Set Y)) w, t.boundary.linearEquiv y w = original y.val w) :
    let r : C(Z, Y) := ⟨s.symm, s.symm.continuous⟩
    ∀ (u : Iso C (r *ᵖ A)) (v : Iso D (r *ᵖ B)),
      (∀ z w, original (r z) (u.linearEquiv z w) = v.linearEquiv z (symbol z w)) →
      Nonempty (TransportedThomRepresentative C D (compactSupportKZeroHomeomorph s originalClass)
        (r ⁻¹' control) symbol) := by
  let r : C(Z, Y) := ⟨s.symm, s.symm.continuous⟩
  let := isFiniteRank_pullback (E := A) r
  let := isFiniteRank_pullback (E := B) r
  intro _ u v h
  let t₁ := t.pullback r s.symm.isProperMap
  let t₂ := t₁.congr u.symm v.symm
  have hpullback :
      compactSupportKZeroHomeomorph s t.compactSupportClass = t₁.compactSupportClass := by
    change compactSupportKZeroPullback r s.symm.isProperMap t.compactSupportClass = _
    exact (t.compactSupportClass_pullback r s.symm.isProperMap).symm
  have hcongr : t₂.compactSupportClass = t₁.compactSupportClass :=
    t₁.compactSupportClass_congr u.symm v.symm
  refine ⟨⟨t₂, (congrArg (compactSupportKZeroHomeomorph s) hclass).trans
    (hpullback.trans hcongr.symm), congrArg (fun K : Set Y ↦ r ⁻¹' K) hcontrol, ?_⟩⟩
  exact congr_pullback_boundary_value r s.symm.isProperMap t u v original symbol ht h

private theorem boundary_congr_eq_of_intertwines
    {Z : Type*} [TopologicalSpace Z] {A B C D : Z → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [∀ z, AddCommGroup (C z)] [∀ z, Module ℂ (C z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [TopologicalSpace (TotalSpace Unit A)] [TopologicalSpace (TotalSpace Unit B)]
    [TopologicalSpace (TotalSpace Unit C)] [TopologicalSpace (TotalSpace Unit D)]
    (t : CompactSupportTriple A B) (e : Iso A C) (f : Iso B D)
    (original : ∀ z, A z →ₗ[ℂ] B z) (transported : ∀ z, C z →ₗ[ℂ] D z)
    (hboundary : ∀ (z : (t.controlᶜ : Set Z)) w, t.boundary.linearEquiv z w = original z w)
    (hcommutes : ∀ z w, f.linearEquiv z (original z w) =
      transported z (e.linearEquiv z w)) :
    ∀ (z : ((t.congr e f).controlᶜ : Set Z)) w,
      (t.congr e f).boundary.linearEquiv z w = transported z w := by
  intro z w
  let inverse := (e.linearEquiv z.val).symm w
  have hfirst := t.congr_apply e f z w
  have hsecond := congrArg (f.linearEquiv z.val) (hboundary z inverse)
  have hthird := hcommutes z.val inverse
  have hlast := congrArg (transported z.val) ((e.linearEquiv z.val).apply_symm_apply w)
  exact hfirst.trans (hsecond.trans (hthird.trans hlast))

/-- Transport the original second supported Thom representative to its prescribed tensor fibers. -/
theorem exists_transportedSupportedThomRepresentative
    {Y : Type (max u_1 u_2)} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {F : Y → Type (u_3)} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (hF : ContinuousHermitianMetric F) (b : SupportBundleTriple Y)
    (ψ : C(Y, I)) (V : Set Y) (hV : IsOpen V) (hb : b.datum.control ⊆ V)
    (hψzero : ∀ y ∈ V, ψ y = 0) (M : Set Y) (hM : IsCompact M) (hψone : ∀ y ∉ M, ψ y = 1)
    (A B : Y → Type (u_2)) [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (source : Iso b.source.Fiber A) (target : Iso b.target.Fiber B)
    (d : ∀ y, A y →ₗ[ℂ] B y) (d' : ∀ y, B y →ₗ[ℂ] A y)
    (hd : ∀ y w, target.linearEquiv y (b.datum.cutoffLinearMap ψ y w) =
      d y (source.linearEquiv y w))
    (hd' : ∀ y w, source.linearEquiv y (b.datum.inverse.cutoffLinearMap ψ y w) =
      d' y (target.linearEquiv y w)) :
    let := fun y ↦ (hF.toCore y).toNormedAddCommGroup
    let := fun y ↦ InnerProductSpace.ofCore (hF.toCore y).toCore
    let Z := TotalSpace Unit F
    let q : C(Z, Y) := ⟨π Unit F, continuous_proj⟩
    let P (i : ZMod 2) := fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F y)) i
    let J₀ := fun y ↦ (A y ⊗[ℂ] P 0 y) × (B y ⊗[ℂ] P 1 y)
    let J₁ := fun y ↦ (B y ⊗[ℂ] P 0 y) × (A y ⊗[ℂ] P 1 y)
    Nonempty (TransportedThomRepresentative (q *ᵖ J₀) (q *ᵖ J₁)
      (hF.supportedThomHom b.compactSupportClass) {z : Z | z.proj ∈ M ∧ z.snd = (0 : F z.proj)}
      (fun z ↦ thomTensorSymbol (d z.proj) (d' z.proj) z.snd)) := by
  classical
  intro normF innerF Z q P J₀ J₁
  let := normF
  let := innerF
  obtain ⟨t, hclass, hcontrol, hboundary⟩ :=
    exists_supportedThomRepresentative hF b ψ V hV hb hψzero M hM hψone
  let forward := b.datum.cutoffLinearMap ψ
  let reverse := b.datum.inverse.cutoffLinearMap ψ
  let vector (z : Z) : F (q z) := z.snd
  obtain ⟨N₀, N₁, hN⟩ := @exists_thomTensorSymbol_nativeComparison Y Z _ _ q F A B
    b.source.Fiber b.target.Fiber
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    b.source.addCommGroup b.source.module b.target.addCommGroup b.target.module
    inferInstance inferInstance inferInstance
    b.source.totalTopology b.target.totalTopology
    hF source target forward reverse d d' vector hd hd'
  have boundary := boundary_congr_eq_of_intertwines t N₀ N₁
    (fun z ↦ thomTensorSymbol (forward (q z)) (reverse (q z)) (vector z))
    (fun z ↦ thomTensorSymbol (d (q z)) (d' (q z)) (vector z))
    hboundary hN
  exact ⟨⟨t.congr N₀ N₁, hclass.trans (t.compactSupportClass_congr N₀ N₁).symm,
    hcontrol, boundary⟩⟩


/-- The transported representative on the original pullback exterior parity fibers. -/
theorem exists_transportedSupportedThomRepresentative_pullback
    {Y : Type (max u_1 u_2)} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {X : Type*} [TopologicalSpace X]
    {F : X → Type (u_3)} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (p : C(Y, X)) (hF : ContinuousHermitianMetric F) (b : SupportBundleTriple Y)
    (ψ : C(Y, I)) (V : Set Y) (hV : IsOpen V) (hb : b.datum.control ⊆ V)
    (hψzero : ∀ y ∈ V, ψ y = 0) (M : Set Y) (hM : IsCompact M) (hψone : ∀ y ∉ M, ψ y = 1)
    (A B : Y → Type (u_2)) [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (source : Iso b.source.Fiber A) (target : Iso b.target.Fiber B)
    (d : ∀ y, A y →ₗ[ℂ] B y) (d' : ∀ y, B y →ₗ[ℂ] A y)
    (hd : ∀ y w, target.linearEquiv y (b.datum.cutoffLinearMap ψ y w) =
      d y (source.linearEquiv y w))
    (hd' : ∀ y w, source.linearEquiv y (b.datum.inverse.cutoffLinearMap ψ y w) =
      d' y (target.linearEquiv y w)) :
    letI : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (F x) :=
      fun x ↦ InnerProductSpace.ofCore (hF.toCore x).toCore
    let Fp := p *ᵖ F
    letI := isFiniteRank_pullback (E := F) p
    letI : ∀ y, NormedAddCommGroup (Fp y) :=
      fun y ↦ ((hF.pullback p).toCore y).toNormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℂ (Fp y) :=
      fun y ↦ InnerProductSpace.ofCore ((hF.pullback p).toCore y).toCore
    let Z := TotalSpace Unit Fp
    let q : C(Z, Y) := ⟨π Unit Fp, continuous_proj⟩
    let P (i : ZMod 2) : Y → Type _ :=
      fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F (p y))) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
      @exteriorParityTopology Y _ (fun y ↦ F (p y))
        (fun y ↦ inferInstanceAs (AddCommGroup (F (p y))))
        (fun y ↦ inferInstanceAs (Module ℂ (F (p y))))
        (Pullback.TotalSpace.topologicalSpace Unit F p) i
    let J₀ := fun y ↦ (A y ⊗[ℂ] P 0 y) × (B y ⊗[ℂ] P 1 y)
    let J₁ := fun y ↦ (B y ⊗[ℂ] P 0 y) × (A y ⊗[ℂ] P 1 y)
    letI : TopologicalSpace (TotalSpace Unit J₀) :=
      inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y ↦
        (A y ⊗[ℂ] P 0 y) × (B y ⊗[ℂ] P 1 y))))
    letI : TopologicalSpace (TotalSpace Unit J₁) :=
      inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y ↦
        (B y ⊗[ℂ] P 0 y) × (A y ⊗[ℂ] P 1 y))))
    ∀ [IsFiniteRank (q *ᵖ J₀)] [IsFiniteRank (q *ᵖ J₁)],
      Nonempty (TransportedThomRepresentative (q *ᵖ J₀) (q *ᵖ J₁)
        ((hF.pullback p).supportedThomHom b.compactSupportClass)
        {z : Z | z.proj ∈ M ∧ z.snd = (0 : Fp z.proj)}
        (fun z ↦ thomTensorSymbol (F := A z.proj) (G := B z.proj)
          (V := F (p z.proj)) (d z.proj) (d' z.proj) z.snd)) := by
  let pullbackTopology : TopologicalSpace (TotalSpace Unit (fun y ↦ F (p y))) :=
    Pullback.TotalSpace.topologicalSpace Unit F p
  let pullbackRank : IsFiniteRank (p *ᵖ F) := isFiniteRank_pullback (E := F) p
  have original := @exists_transportedSupportedThomRepresentative.{u_1, u_2, u_3} Y _ _ _
    (fun y ↦ F (p y)) (fun y ↦ inferInstanceAs (AddCommGroup (F (p y))))
    (fun y ↦ inferInstanceAs (Module ℂ (F (p y)))) pullbackTopology pullbackRank
    (hF.pullback p) b ψ V hV hb hψzero M hM hψone A B
    _ _ _ _ _ _ _ _ source target d d' hd hd'
  intros
  as_aux_lemma => exact original

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
