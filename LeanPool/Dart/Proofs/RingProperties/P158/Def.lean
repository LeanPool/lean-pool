/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Ideal.Defs

/-! # Database of Ring Theory property 000158 -/

@[expose] public section

universe u

namespace DartLean

namespace P158

/-- "Internal cancellation": whenever `R = A ⊕ B = A' ⊕ B'` as (left) ideals and `A ≅ A'` as
modules, also `B ≅ B'`. -/
def IC (R : Type u) [Ring R] : Prop :=
  ∀ A B A' B' : Ideal R, IsCompl A B → IsCompl A' B' →
    Nonempty (A ≃ₗ[R] A') → Nonempty (B ≃ₗ[R] B')

section Semilinear

variable {R S : Type u} [Ring R] [Ring S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A submodule of `R` is `σ`-semilinearly isomorphic to its image in `S`. -/
noncomputable def mapEquiv (e : R ≃ₛₗ[σ] S) (A : Ideal R) :
    A ≃ₛₗ[σ] Submodule.map (e : R →ₛₗ[σ] S) A :=
  Submodule.equivMapOfInjective _ e.injective A

end Semilinear

section KhuranaLam

/-! ### Khurana–Lam: IC ↔ regular elements of the endomorphism ring are unit-regular

Following Khurana–Lam, *Rings with internal cancellation*, J. Algebra **284** (2005) 153–172,
we prove that internal cancellation for a module `M` is equivalent to "every von Neumann
regular element of `End M` is unit-regular" (`RegUReg`), a condition that transfers along
multiplicative isomorphisms and is invariant under passing to the opposite ring (it is a
palindromic element condition). Since `Module.End R R ≃+* Rᵐᵒᵖ`, this yields the left-right
symmetry of the IC condition: `IC R → RegUReg Rᵐᵒᵖ → RegUReg (Rᵐᵒᵖ)ᵐᵒᵖ → IC Rᵐᵒᵖ`.

Both directions are pure endomorphism-algebra computations, so no corner-ring/idempotent
element dictionaries are needed. -/

/-- "Every (von Neumann) regular element is unit-regular", as a condition on a monoid. -/
def RegUReg (S : Type*) [Monoid S] : Prop :=
  ∀ a : S, (∃ x, a * x * a = a) → ∃ u : Sˣ, a * (u : S) * a = a

theorem RegUReg.of_mulEquiv {S T : Type*} [Monoid S] [Monoid T] (e : S ≃* T)
    (h : RegUReg S) : RegUReg T := by
  rintro a ⟨x, hx⟩
  obtain ⟨u, hu⟩ := h (e.symm a) ⟨e.symm x, by rw [← map_mul, ← map_mul, hx]⟩
  refine ⟨Units.map e.toMonoidHom u, ?_⟩
  simpa [map_mul] using congrArg e hu

/-- Unit-regularity of all regular elements is invariant under passing to the opposite
monoid, because `a * x * a = a` is a palindromic condition. -/
theorem RegUReg.op {S : Type*} [Monoid S] (h : RegUReg S) : RegUReg Sᵐᵒᵖ := by
  rintro a ⟨x, hx⟩
  obtain ⟨u, hu⟩ :=
    h a.unop ⟨x.unop, by simpa [mul_assoc] using congrArg MulOpposite.unop hx⟩
  refine ⟨⟨MulOpposite.op (u : S), MulOpposite.op ((u⁻¹ : Sˣ) : S), ?_, ?_⟩, ?_⟩
  · rw [← MulOpposite.op_mul, u.inv_mul, MulOpposite.op_one]
  · rw [← MulOpposite.op_mul, u.mul_inv, MulOpposite.op_one]
  · apply MulOpposite.unop_injective
    simpa [mul_assoc] using hu

/-- Internal cancellation for an arbitrary module: whenever `M = A ⊕ B = A' ⊕ B'` and
`A ≅ A'`, also `B ≅ B'`. `IC R` is definitionally `ICMod R R`. -/
def ICMod (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ A B A' B' : Submodule R M, IsCompl A B → IsCompl A' B' →
    Nonempty (A ≃ₗ[R] A') → Nonempty (B ≃ₗ[R] B')

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Khurana–Lam, one direction: internal cancellation forces every regular endomorphism to
be unit-regular. If `α = α ∘ β ∘ α`, the idempotents `β * α` and `α * β` decompose
`M = range (β * α) ⊕ ker (β * α) = range (α * β) ⊕ ker (α * β)` and `α` restricts to an
isomorphism of the ranges, so IC gives an isomorphism `ψ` of the kernels; the glued
automorphism `θ = (α restricted) ⊕ ψ` satisfies `α ∘ θ⁻¹ ∘ α = α`. -/
theorem ICMod.regUReg_end (h : ICMod R M) : RegUReg (Module.End R M) := by
  rintro α ⟨β, hβ⟩
  have hp : IsIdempotentElem (α * β) := by
    change α * β * (α * β) = α * β
    rw [← mul_assoc, hβ]
  have hq : IsIdempotentElem (β * α) := by
    change β * α * (β * α) = β * α
    rw [mul_assoc, ← mul_assoc α, hβ]
  have hαq : ∀ x : M, α ((β * α) x) = α x := by
    intro x
    have h1 : α * (β * α) = α := by rw [← mul_assoc]; exact hβ
    calc α ((β * α) x) = (α * (β * α)) x := rfl
      _ = α x := by rw [h1]
  -- `α` restricts to an isomorphism `range (β * α) ≃ range (α * β)`.
  have hmapsto : ∀ x ∈ LinearMap.range (β * α), α x ∈ LinearMap.range (α * β) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨α y, rfl⟩
  let ρ : LinearMap.range (β * α) →ₗ[R] LinearMap.range (α * β) :=
    (α : M →ₗ[R] M).restrict hmapsto
  have hinj : Function.Injective ρ := by
    intro x y hxy
    have hcoe : α (↑x : M) = α ↑y := congrArg Subtype.val hxy
    have hker : (↑x - ↑y : M) ∈ LinearMap.ker (β * α) := by
      rw [LinearMap.mem_ker]
      change β (α ((↑x : M) - ↑y)) = 0
      rw [map_sub, hcoe, sub_self, map_zero]
    have hmem : (↑x - ↑y : M) ∈ LinearMap.range (β * α) := sub_mem x.property y.property
    have h0 := Submodule.disjoint_def.mp
      (LinearMap.IsIdempotentElem.isCompl hq).disjoint _ hmem hker
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hsurj : Function.Surjective ρ := by
    rintro ⟨_, y, rfl⟩
    refine ⟨⟨(β * α) (β y), ⟨β y, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change α ((β * α) (β y)) = (α * β) y
    rw [hαq (β y)]
    rfl
  obtain ⟨ψ⟩ := h _ _ _ _ (LinearMap.IsIdempotentElem.isCompl hq)
    (LinearMap.IsIdempotentElem.isCompl hp)
    ⟨LinearEquiv.ofBijective ρ ⟨hinj, hsurj⟩⟩
  -- Glue into an automorphism of `M`.
  let θ : M ≃ₗ[R] M :=
    ((Submodule.prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hq)).symm.trans
      ((LinearEquiv.ofBijective ρ ⟨hinj, hsurj⟩).prodCongr ψ)).trans
      (Submodule.prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hp))
  have hθ : ∀ x : LinearMap.range (β * α), θ ↑x = α ↑x := by
    intro x
    simp only [θ, LinearEquiv.trans_apply, Submodule.prodEquivOfIsCompl_symm_apply_left,
      LinearEquiv.prodCongr_apply, map_zero, Submodule.coe_prodEquivOfIsCompl',
      ZeroMemClass.coe_zero, add_zero]
    rfl
  refine ⟨⟨θ.symm.toLinearMap, θ.toLinearMap, ?_, ?_⟩, ?_⟩
  · ext x
    simp [mul_apply_eq_comp]
  · ext x
    simp [mul_apply_eq_comp]
  · ext x
    change α (θ.symm (α x)) = α x
    have h1 : θ ((β * α) x) = α x :=
      (hθ ⟨(β * α) x, LinearMap.mem_range_self _ x⟩).trans (hαq x)
    have h2 : θ.symm (α x) = (β * α) x := by
      rw [← h1, LinearEquiv.symm_apply_apply]
    rw [h2]
    exact hαq x

/-- Khurana–Lam, the other direction: if every regular endomorphism of `M` is unit-regular,
then `M` has internal cancellation. Given `M = A ⊕ B = A' ⊕ B'` and `φ : A ≅ A'`, the
endomorphism `α = incl_{A'} ∘ φ ∘ proj_A` is regular, so `α ∘ γ ∘ α = α` for some
automorphism `γ`; then `B = ker α = ker (γ ∘ α) ≅ M ⧸ range (γ ∘ α) ≅ M ⧸ range α
= M ⧸ A' ≅ B'`. -/
theorem RegUReg.icMod (h : RegUReg (Module.End R M)) : ICMod R M := by
  intro A B A' B' hAB hA'B' hiso
  obtain ⟨φ⟩ := hiso
  set π : M →ₗ[R] A := A.projectionOnto B hAB with hπ_def
  set π' : M →ₗ[R] A' := A'.projectionOnto B' hA'B' with hπ'_def
  set α : Module.End R M := A'.subtype ∘ₗ φ.toLinearMap ∘ₗ π with hα_def
  set β : Module.End R M := A.subtype ∘ₗ φ.symm.toLinearMap ∘ₗ π' with hβ_def
  have hα_apply : ∀ x : M, α x = ↑(φ (π x)) := fun x ↦ rfl
  have hreg : α * β * α = α := by
    ext x
    change α (β (α x)) = α x
    rw [hα_apply x]
    change α ↑(φ.symm (π' ↑(φ (π x)))) = ↑(φ (π x))
    rw [Submodule.projectionOnto_apply_left hA'B', φ.symm_apply_apply]
    rw [hα_apply, Submodule.projectionOnto_apply_left hAB]
  obtain ⟨u, hu⟩ := h α ⟨β, hreg⟩
  -- The unit `u` as a linear automorphism `γ`.
  let γ : M ≃ₗ[R] M := LinearEquiv.ofLinearMap ((u : Module.End R M) : M →ₗ[R] M)
    (((u⁻¹ : (Module.End R M)ˣ) : Module.End R M) : M →ₗ[R] M)
    (by rw [← Module.End.mul_eq_comp, u.mul_inv]; rfl)
    (by rw [← Module.End.mul_eq_comp, u.inv_mul]; rfl)
  have hγ_apply : ∀ x : M, γ x = (u : Module.End R M) x := fun x ↦ rfl
  -- The idempotent `f = u * α` has `ker f = ker α = B` and `range f = γ '' A'`.
  have hf : IsIdempotentElem ((u : Module.End R M) * α) := by
    change ↑u * α * (↑u * α) = ↑u * α
    rw [mul_assoc, ← mul_assoc α, hu]
  have hkerα : LinearMap.ker α = B := by
    ext x
    rw [LinearMap.mem_ker, hα_apply x, ZeroMemClass.coe_eq_zero,
      LinearEquiv.map_eq_zero_iff]
    exact Submodule.projectionOnto_apply_eq_zero_iff hAB
  have hkerf : LinearMap.ker ((u : Module.End R M) * α) = B := by
    rw [← hkerα]
    ext x
    simp only [LinearMap.mem_ker, mul_apply_eq_comp]
    constructor
    · intro hx
      have : γ (α x) = γ 0 := by rw [map_zero]; exact hx
      exact γ.injective this
    · intro hx
      rw [hx, map_zero]
  have hrangeα : LinearMap.range α = A' := by
    rw [hα_def]
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_projectionOnto,
      Submodule.map_top, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hrangef : LinearMap.range ((u : Module.End R M) * α)
      = Submodule.map (γ : M →ₗ[R] M) A' := by
    rw [← hrangeα, Module.End.mul_eq_comp, LinearMap.range_comp]
    rfl
  refine ⟨?_⟩
  -- Chain: B = ker f ≅ M ⧸ range f = M ⧸ γ(A') ≅ M ⧸ A' ≅ B'.
  have e1 : (B : Submodule R M) ≃ₗ[R] LinearMap.ker ((u : Module.End R M) * α) :=
    LinearEquiv.ofEq _ _ hkerf.symm
  have e2 : (LinearMap.ker ((u : Module.End R M) * α) : Submodule R M)
      ≃ₗ[R] (M ⧸ LinearMap.range ((u : Module.End R M) * α)) :=
    (Submodule.quotientEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hf)).symm
  have e3 : (M ⧸ LinearMap.range ((u : Module.End R M) * α))
      ≃ₗ[R] (M ⧸ Submodule.map (γ : M →ₗ[R] M) A') :=
    Submodule.quotEquivOfEq _ _ hrangef
  have e4 : (M ⧸ Submodule.map (γ : M →ₗ[R] M) A') ≃ₗ[R] (M ⧸ A') :=
    (Submodule.Quotient.equiv A' (Submodule.map (γ : M →ₗ[R] M) A') γ rfl).symm
  have e5 : (M ⧸ A') ≃ₗ[R] B' := Submodule.quotientEquivOfIsCompl A' B' hA'B'
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

end KhuranaLam

end P158

section Semilinear'

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Heterogeneous restatement of `P158.mapEquiv`. -/
noncomputable def P158.mapEquiv' (e : R ≃ₛₗ[σ] S) (A : Ideal R) :
    A ≃ₛₗ[σ] Submodule.map (e : R →ₛₗ[σ] S) A :=
  Submodule.equivMapOfInjective _ e.injective A

/-- Module isomorphisms between ideals push forward along a semilinear equivalence of the
ambient rings. -/
theorem P158.nonempty_map' (e : R ≃ₛₗ[σ] S) {A A' : Ideal R} (h : Nonempty (A ≃ₗ[R] A')) :
    Nonempty (Submodule.map (e : R →ₛₗ[σ] S) A ≃ₗ[S] Submodule.map (e : R →ₛₗ[σ] S) A') := by
  obtain ⟨f⟩ := h
  exact ⟨((P158.mapEquiv' e A).symm.trans f).trans (P158.mapEquiv' e A')⟩

end Semilinear'

/-- Transfer of `IC` (internal cancellation) along a ring isomorphism (`R` and `S` need not share
a universe). -/
theorem P158.ic_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : P158.IC R) :
    P158.IC S := by
  have := RingHomInvPair.of_ringEquiv φ
  have := RingHomInvPair.symm (φ : R →+* S) (φ.symm : S →+* R)
  set e : R ≃ₛₗ[(φ : R →+* S)] S := φ.toSemilinearEquiv with he
  set ord : Ideal R ≃o Ideal S := Submodule.orderIsoMapComap e with hord
  intro A B A' B' hAB hA'B' hiso
  have hmap : ∀ X : Ideal R, Submodule.map (e : R →ₛₗ[(φ : R →+* S)] S) X = ord X := fun X ↦
    (Submodule.orderIsoMapComap_apply e X).symm
  have hsymm : ∀ Y : Ideal S,
      Submodule.map (e.symm : S →ₛₗ[(φ.symm : S →+* R)] R) Y = ord.symm Y := fun Y ↦
    (Submodule.orderIsoMapComap_symm_apply' e Y).symm
  have hiso' : Nonempty ((ord.symm A) ≃ₗ[R] (ord.symm A')) := by
    have := P158.nonempty_map' e.symm hiso
    rwa [hsymm A, hsymm A'] at this
  have hb := h (ord.symm A) (ord.symm B) (ord.symm A') (ord.symm B')
    (by simpa using ord.symm.isCompl hAB) (by simpa using ord.symm.isCompl hA'B') hiso'
  have := P158.nonempty_map' e hb
  rwa [hmap, hmap, ord.apply_symm_apply, ord.apply_symm_apply] at this

open P158 in
/-- DART's `PROP_000158`, "IC ring" (internal cancellation): if `A ⊕ B = R` and `A' ⊕ B' = R` are
two decompositions of `R` into (one-sided) ideals and `A ≅ A'`, then also `B ≅ B'`.

Stated on Mathlib's default side: `Ideal R = Submodule R R` is the lattice of *left* ideals and
the isomorphisms are of left `R`-modules. DART states it for right ideals but explicitly records
`symmetric: true` — "(This condition turns out to be left-right symmetric.)" — so no
generality is lost.

The left-right symmetry is Khurana–Lam's theorem (J. Algebra 284 (2005), 153–172): `IC R`
is equivalent to every von Neumann regular element being unit-regular, a manifestly
left-right symmetric condition; see the `KhuranaLam` section above. -/
@[dart_property]
def P158 : SymmetricRingProperty where
  toPred R := IC R
  well_defined φ h := P158.ic_map' φ h
  symmetric {R} _ h := by
    have h0 : ICMod R R := h
    have h1 : RegUReg (Module.End R R) := h0.regUReg_end
    have h2 : RegUReg Rᵐᵒᵖ :=
      RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h1
    have h3 : RegUReg (Rᵐᵒᵖ)ᵐᵒᵖ := h2.op
    have h4 : RegUReg (Module.End Rᵐᵒᵖ Rᵐᵒᵖ) :=
      RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf Rᵐᵒᵖ).toMulEquiv h3
    exact h4.icMod

section

universe v w

/-- `P158` is invariant under `ULift`. -/
theorem P158.ulift_iff : RingPropertyULifts.{v, w} P158 P158 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P158.ic_map' ULift.ringEquiv h, fun h => P158.ic_map' ULift.ringEquiv.symm h⟩

end

end DartLean
