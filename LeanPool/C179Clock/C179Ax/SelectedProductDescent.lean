/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.WeightedProducts
public import LeanPool.C179Clock.C179Ax.SelectedBasis
public import LeanPool.C179Clock.C179Ax.CoordinateField
public import LeanPool.C179Clock.C179Ax.FinitePartial

/-! # Selected Product Descent

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.SelectedProductDescent
open Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
variable {C E F ι : Type} [Field C] [Field E] [Field F] [CharZero C] [CharZero F]
    [Algebra C E] [Algebra E F] [Algebra C F] [IsScalarTower C E F]
    [Algebra.EssFiniteType C E] [Fintype ι]
local notation "j" => algebraMap E F

omit [CharZero F] [Algebra.EssFiniteType C E] in
/-- A genuinely moving product cannot be algebraic over differential constants,
even if the algebraic-constant field has not been assumed algebraically closed. -/
theorem transcendental_of_moving (d : Derivation C E F) (u : E) (hu : d u ≠ 0) :
    Transcendental C u := by
  intro h
  apply hu
  exact FinitePartial.ambient_unique d (0 : Derivation C E F)
    (fun c : C => d.map_algebraMap c) u (minpoly.irreducible h.isIntegral).separable

/-- Complete the contradiction at the actual selected product.  Rather than
postulating a uniformizer, extend that product to a transcendence basis and use
all other basis elements as k. The original constant weights stay Q-independent
inside k, and the finite rational trace/norm obstruction applies. -/
theorem contradiction (d : Derivation C F F) (x y : ι → E) (hn : ∀ i, y i ≠ 0)
    (ode : ∀ i, d (j (y i)) = j (y i) * d (j (x i)))
    (ind : ∀ z : ι→ℚ,d (∑ i,(z i:F)*j (x i))=0 → ∀ i,z i=0)
    (c : ι→C) (cn : ∃ i,c i≠0)
    (rel : ∀ D : Derivation C E E,∑ i,algebraMap C E (c i)*(D (y i)/y i-D (x i))=0) : False := by
  classical
  obtain ⟨n,w,m,wi,⟨q,i,nonzero⟩,proof⟩ := WeightedProducts.integerize y x hn c cn rel
  let U (s : Fin n) := ∏ i,y i^(m s i)
  have Un (s) : U s≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hn i))
  have hn' (i) : j (y i)≠0 := (map_ne_zero_iff (algebraMap E F) (algebraMap E F).injective).mpr (hn
    i)
  have trans : Transcendental C (U q) := by
    apply transcendental_of_moving (d.compAlgebraMap E)
    change d (j (∏ i,y i^(m q i)))≠0
    simp only [map_prod,map_zpow₀]
    exact IntegerProducts.selected_product_nonconstant d (fun i => j (x i)) (fun i => j (y i))
      hn' ode ind (m q) ⟨i,nonzero⟩
  have single : AlgebraicIndepOn C id ({U q}:Set E) := by
    let site : ↥({U q}:Set E) := ⟨U q,rfl⟩
    exact (algebraicIndependent_singleton_iff (R:=C)
      (x:=fun a:↥({U q}:Set E)=>a.val) site).mpr trans
  obtain ⟨T,sub,basis⟩ := BasisChoice.basis_superset single
  let t : T := ⟨U q,sub (by simp)⟩
  let B := adjoin C (T \ {(t:E)})
  obtain ⟨tr,fin⟩ := SelectedBasis.basis_coordinate basis t
  have : FiniteDimensional B⟮(U q)⟯ E := fin
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap C B).injective
  let wB : Fin n→B := fun l=>algebraMap C B (w l)
  let f : C→ₗ[ℚ] B := {
    toFun := algebraMap C B
    map_add' := map_add _
    map_smul' := fun r a => by simp [Algebra.smul_def] }
  have wi' : LinearIndependent ℚ wB := wi.map' f (LinearMap.ker_eq_bot.mpr (algebraMap C
    B).injective)
  apply CoordinateField.impossible wB wi' U Un q tr (∑ i,algebraMap C E (c i)*x i)
  intro D
  have P := proof (D.restrictScalars C)
  simpa only [Derivation.restrictScalars_apply,wB,U,← IsScalarTower.algebraMap_apply C B E] using P

end C179Ax.SelectedProductDescent
