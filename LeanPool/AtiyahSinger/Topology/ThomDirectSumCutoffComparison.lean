/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomDirectSumRepresentative
public import LeanPool.AtiyahSinger.Topology.ThomCutoffAffineSymbol
public import LeanPool.AtiyahSinger.Topology.ThomCutoffAffineHomotopy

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
