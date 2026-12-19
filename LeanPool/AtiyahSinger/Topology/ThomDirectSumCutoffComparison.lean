/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomDirectSumRepresentative

/-!
# Comparing the direct and iterated Thom cutoff symbols

A common compact control identifies the original two Thom symbols by their affine homotopy.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

private theorem thomTensorSymbol_affine {A₀ A₁ V : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d₀ d₁ : A₀ →ₗ[ℂ] A₁) (d₀' d₁' : A₁ →ₗ[ℂ] A₀)
    (v : V) (r s : ℂ) (hrs : r + s = 1) :
    thomTensorSymbol (r • d₀ + s • d₁) (r • d₀' + s • d₁') v =
      r • thomTensorSymbol d₀ d₀' v + s • thomTensorSymbol d₁ d₁' v := by
  as_aux_lemma =>
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;>
      intro a b <;> apply Prod.ext <;>
      simp only [thomTensorSymbol, LinearMap.coe_comp, LinearMap.coe_inl,
          LinearMap.coe_inr, Function.comp_apply, LinearMap.prod_apply, Function.prod_apply,
          LinearMap.coprod_apply, TensorProduct.map_tmul, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_coe, id_eq, TensorProduct.add_tmul,
          LinearMap.neg_apply, map_zero, add_zero, zero_add, LinearMap.coe_add,
          LinearMap.coe_smul, Pi.add_apply, Pi.smul_apply, Prod.smul_mk,
          TensorProduct.smul_tmul', Prod.mk_add_mk, neg_add_rev, smul_neg]
    · rw [← TensorProduct.add_tmul, ← add_smul, hrs, one_smul]
    · rw [← neg_add, ← TensorProduct.add_tmul, ← add_smul, hrs, one_smul]
    · exact add_comm _ _

private theorem complex_affine_coefficient {L : Type*} [AddCommGroup L] [Module ℂ L]
    (τ x : ℝ) (w : L) :
    ((1 - τ : ℝ) : ℂ) • (x : ℂ) • w + (τ : ℂ) • w =
      (((1 - τ) * x + τ : ℝ) : ℂ) • w := by
  rw [Complex.ofReal_add, Complex.ofReal_mul, add_smul, smul_smul]

private theorem thomTensorSymbol_cutoff_affine {A B V : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] A) (a : ℝ) (ψ τ : Set.Icc (0 : ℝ) 1) (v : V) :
    (((1 - (τ : ℝ) : ℝ) : ℂ)) •
        thomTensorSymbol ((ψ : ℂ) • d) ((((ψ : ℝ) / a : ℝ) : ℂ) • (-g)) v +
      ((τ : ℝ) : ℂ) • thomTensorSymbol d (-g) v =
    thomTensorSymbol
      ((((1 - (τ : ℝ)) * (ψ : ℝ) + τ : ℝ) : ℂ) • d)
      ((((1 - (τ : ℝ)) * ((ψ : ℝ) / a) + τ : ℝ) : ℂ) • (-g)) v := by
  have hτ : (((1 - (τ : ℝ) : ℝ) : ℂ)) + ((τ : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  let r : ℂ := ((1 - (τ : ℝ) : ℝ) : ℂ)
  let s : ℂ := τ
  let d₀ : A →ₗ[ℂ] B := (ψ : ℂ) • d
  let g₀ : B →ₗ[ℂ] A := ((((ψ : ℝ) / a : ℝ) : ℂ) • (-g))
  have h := thomTensorSymbol_affine (A₀ := A) (A₁ := B) (V := V) d₀ d g₀ (-g) v r s hτ
  exact h.symm.trans (congrArg₂ (fun k l ↦ thomTensorSymbol (F := A) (G := B) k l v)
    (complex_affine_coefficient τ ψ d) (complex_affine_coefficient τ ((ψ : ℝ) / a) (-g)))

private theorem thomTensorSymbol_cutoff_affine_bijective {A : Type _} {B : Type _} {V : Type _}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (d : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] A) (a : ℝ) (ψ τ : Set.Icc (0 : ℝ) 1) (v : V)
    (hnonneg : 0 ≤ a)
    (hsquare₀ : g.comp d = -(a : ℂ) • LinearMap.id)
    (hsquare₁ : d.comp g = -(a : ℂ) • LinearMap.id)
    (hpositive : 0 < (ψ : ℝ) * a + ‖v‖ ^ 2) :
    Function.Bijective
      (((1 - (τ : ℝ) : ℝ) : ℂ) •
          thomTensorSymbol ((ψ : ℂ) • d) ((((ψ : ℝ) / a : ℝ) : ℂ) • (-g)) v +
        ((τ : ℝ) : ℂ) • thomTensorSymbol d (-g) v).toFun := by
  have hscalar₀ : (-g).comp d = (a : ℂ) • LinearMap.id := by
    rw [LinearMap.neg_comp, hsquare₀]
    simp only [neg_smul, neg_neg]
  have hscalar₁ : d.comp (-g) = (a : ℂ) • LinearMap.id := by
    rw [LinearMap.comp_neg, hsquare₁]
    simp only [neg_smul, neg_neg]
  have heq := thomTensorSymbol_cutoff_affine d g a ψ τ v
  have hbij := thomTensorSymbol_cutoff_homotopy_bijective d (-g) a ψ τ v
    hnonneg hscalar₀ hscalar₁ hpositive
  exact (congrArg (fun (L : _ →ₗ[ℂ] _) ↦ Function.Bijective (⇑L)) heq).mpr hbij

private theorem bijective_affine_of_eq {A : Type _} {B : Type _}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (r s : ℂ) (f g f' g' : A →ₗ[ℂ] B) (hf : f = f') (hg : g = g')
    (h : Function.Bijective (r • f' + s • g').toFun) :
    Function.Bijective (r • f + s • g).toFun := by
  rw [hf, hg]
  exact h

private theorem compactSupportClass_eq_of_bijective_affine_symbols
    {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    {A B : Z → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (t c : CompactSupportTriple A B) (hct : c.control ⊆ t.control)
    (d₀ d₁ : ∀ z, A z →ₗ[ℂ] B z)
    (ht : ∀ (z : (t.controlᶜ : Set Z)) w, t.boundary.linearEquiv z w = d₀ z.val w)
    (hc : ∀ (z : (c.controlᶜ : Set Z)) w, c.boundary.linearEquiv z w = d₁ z.val w)
    (hbij : ∀ (τ : unitInterval) (z : (t.controlᶜ : Set Z)),
      Function.Bijective
        ((((1 - (τ : ℝ) : ℝ) : ℂ) • d₀ z.val + ((τ : ℝ) : ℂ) • d₁ z.val).toFun)) :
    t.compactSupportClass = c.compactSupportClass := by
  apply CompactSupportTriple.compactSupportClass_eq_of_homotopic
  apply CompactSupportTriple.homotopic_of_bijective_affine t c
    t.control t.isCompact_control (Set.Subset.refl _) hct
  intro τ z
  let x : (c.controlᶜ : Set Z) := ⟨z.val, fun h ↦ z.property (hct h)⟩
  let f : A z.val →ₗ[ℂ] B z.val :=
    ((t.enlarge t.control t.isCompact_control (Set.Subset.refl _)).boundary.linearEquiv
      z).toLinearMap
  let g : A z.val →ₗ[ℂ] B z.val :=
    ((c.enlarge t.control t.isCompact_control hct).boundary.linearEquiv z).toLinearMap
  have hleft : f = d₀ z.val :=
    LinearMap.ext (fun w ↦
      (t.enlarge_apply t.control t.isCompact_control (Set.Subset.refl _) z w).trans (ht z w))
  have hright : g = d₁ z.val :=
    LinearMap.ext (fun w ↦ (c.enlarge_apply t.control t.isCompact_control hct z w).trans (hc x w))
  exact bijective_affine_of_eq _ _ _ _ _ _ hleft hright (hbij τ z)

private theorem compactSupportClass_eq_of_thom_cutoff
    {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Z]
    [LocallyCompactSpace Z] [T2Space Z]
    (p : C(X, Y)) (q : C(Z, X)) (A B : X → Type*) (V : Y → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    (ψ : X → unitInterval) (r : X → ℝ)
    (d : ∀ x, A x →ₗ[ℂ] B x) (g : ∀ x, B x →ₗ[ℂ] A x) (v : ∀ z, V (p (q z)))
    (h₀ : ∀ x, (g x).comp (d x) = -(r x : ℂ) • LinearMap.id)
    (h₁ : ∀ x, (d x).comp (g x) = -(r x : ℂ) • LinearMap.id)
    (hn : ∀ x, 0 ≤ r x) :
    let P (i : ZMod 2) : X → Type _ :=
      p *ᵖ (fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (V y)) i)
    let U := fun x ↦ (A x ⊗[ℂ] P 0 x) × (B x ⊗[ℂ] P 1 x)
    let W := fun x ↦ (B x ⊗[ℂ] P 0 x) × (A x ⊗[ℂ] P 1 x)
    ∀ [TopologicalSpace (TotalSpace Unit U)] [TopologicalSpace (TotalSpace Unit W)]
      [IsFiniteRank (q *ᵖ U)] [IsFiniteRank (q *ᵖ W)]
      (t c : CompactSupportTriple (q *ᵖ U) (q *ᵖ W)),
      c.control ⊆ t.control →
      (∀ z ∉ t.control, 0 < (ψ (q z) : ℝ) * r (q z) + ‖v z‖ ^ 2) →
      (∀ z : (t.controlᶜ : Set Z), ∀ w, t.boundary.linearEquiv z w =
        thomTensorSymbol ((ψ (q z.val) : ℂ) • d (q z.val))
          (((((ψ (q z.val) : ℝ) / r (q z.val)) : ℝ) : ℂ) • (-g (q z.val))) (v z.val) w) →
      (∀ z : (c.controlᶜ : Set Z), ∀ w, c.boundary.linearEquiv z w =
        thomTensorSymbol (d (q z.val)) (-g (q z.val)) (v z.val) w) →
      t.compactSupportClass = c.compactSupportClass := by
  intro P U W _ _ _ _ t c hct hp ht hc
  let d₀ (z : Z) : (q *ᵖ U) z →ₗ[ℂ] (q *ᵖ W) z :=
    thomTensorSymbol ((ψ (q z) : ℂ) • d (q z))
      ((((ψ (q z) : ℝ) / r (q z) : ℝ) : ℂ) • (-g (q z))) (v z)
  let d₁ (z : Z) : (q *ᵖ U) z →ₗ[ℂ] (q *ᵖ W) z :=
    thomTensorSymbol (d (q z)) (-g (q z)) (v z)
  apply compactSupportClass_eq_of_bijective_affine_symbols t c hct d₀ d₁ ht hc
  intro τ z
  let x := q z.val
  exact thomTensorSymbol_cutoff_affine_bijective (d x) (g x) (r x) (ψ x) τ (v z.val)
    (hn x) (h₀ x) (h₁ x) (hp z.val z.property)

/-- Compare the transported Thom representatives by the common cutoff homotopy. -/
theorem transportedThomClasses_eq_of_cutoff
    {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace Z] [LocallyCompactSpace Z] [T2Space Z]
    (p : C(X, Y)) (q : C(Z, X)) (A B : X → Type*) (V : Y → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    (ψ : X → unitInterval) (r : X → ℝ)
    (d : ∀ x, A x →ₗ[ℂ] B x) (g : ∀ x, B x →ₗ[ℂ] A x) (v : ∀ z, V (p (q z)))
    (h₀ : ∀ x, (g x).comp (d x) = -(r x : ℂ) • LinearMap.id)
    (h₁ : ∀ x, (d x).comp (g x) = -(r x : ℂ) • LinearMap.id)
    (hn : ∀ x, 0 ≤ r x) :
    let P (i : ZMod 2) : X → Type _ :=
      p *ᵖ (fun y ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (V y)) i)
    let U := fun x ↦ (A x ⊗[ℂ] P 0 x) × (B x ⊗[ℂ] P 1 x)
    let W := fun x ↦ (B x ⊗[ℂ] P 0 x) × (A x ⊗[ℂ] P 1 x)
    ∀ [TopologicalSpace (TotalSpace Unit U)] [TopologicalSpace (TotalSpace Unit W)]
      [IsFiniteRank (q *ᵖ U)] [IsFiniteRank (q *ᵖ W)]
      (mapClass : CompactSupportKZero X → CompactSupportKZero Z)
      (a b : CompactSupportKZero X) (_hclass : a = b)
      (directClass : CompactSupportKZero Z) (Kt Kc : Set Z)
      (_t : Nonempty (TransportedThomRepresentative (q *ᵖ U) (q *ᵖ W) (mapClass b) Kt
        (fun z ↦ thomTensorSymbol ((ψ (q z) : ℂ) • d (q z))
          (((((ψ (q z) : ℝ) / r (q z)) : ℝ) : ℂ) • (-g (q z))) (v z))))
      (_c : Nonempty (TransportedThomRepresentative (q *ᵖ U) (q *ᵖ W) directClass Kc
        (fun z ↦ thomTensorSymbol (d (q z)) (-g (q z)) (v z)))),
      Kc ⊆ Kt →
      (∀ z ∉ Kt, 0 < (ψ (q z) : ℝ) * r (q z) + ‖v z‖ ^ 2) →
      directClass = mapClass a := by
  intro P U W _ _ _ _ mapClass a b hclass directClass Kt Kc tData cData hct hpositive
  obtain ⟨t⟩ := tData
  obtain ⟨c⟩ := cData
  have hsubset : c.datum.control ⊆ t.datum.control := by
    rw [c.control_eq, t.control_eq]
    exact hct
  have hp (z : Z) (hz : z ∉ t.datum.control) :
      0 < (ψ (q z) : ℝ) * r (q z) + ‖v z‖ ^ 2 :=
    hpositive z (fun h ↦ hz (t.control_eq.symm ▸ h))
  have hsame := compactSupportClass_eq_of_thom_cutoff p q A B V ψ r d g v h₀ h₁ hn
    t.datum c.datum hsubset hp t.boundary_eq c.boundary_eq
  exact c.class_eq.trans (hsame.symm.trans (t.class_eq.symm.trans (congrArg mapClass hclass).symm))

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
